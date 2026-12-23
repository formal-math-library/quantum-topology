import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Barycentric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- pasting along the closed hulls of a finite complex -/
theorem cont_paste {Z : Type*} [TopologicalSpace Z] (T : SimplicialComplex ℝ E)
    (hT : T.faces.Finite) {A : Set E} (hA : A ⊆ T.space) (f : A → Z)
    (h : ∀ s ∈ T.faces, ∃ g : E → Z, ContinuousOn g (convexHull ℝ (s : Set E)) ∧
      ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = g x) : Continuous f := by
  have : Finite T.faces := hT.to_subtype
  refine LocallyFinite.continuous (f := fun s : T.faces =>
    (Subtype.val : A → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E))
    (locallyFinite_of_finite _) ?_ (fun s => ?_) (fun s => ?_)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs, hx⟩ := (SimplicialComplex.mem_space_iff (K := T)).1 (hA x.2)
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  · have hc : IsClosed (convexHull ℝ ((s : Finset E) : Set E)) :=
      (s : Finset E).finite_toSet.isClosed_convexHull ℝ
    exact hc.preimage continuous_subtype_val
  · obtain ⟨g, hg, hfg⟩ := h s s.2
    exact (hg.comp continuous_subtype_val.continuousOn (fun x hx => hx)).congr
      fun x hx => hfg x hx

/-- `w` is a system of affine weights of `y` supported on `s` -/
def IsWt (s : Finset E) (y : E) (w : E → ℝ) : Prop :=
  (∀ p, p ∉ s → w p = 0) ∧ ∑ p ∈ s, w p = 1 ∧ ∑ p ∈ s, w p • p = y

theorem wt_unique_face {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {y : E}
    {w v : E → ℝ} (hw : IsWt s y w) (hv : IsWt s y v) : w = v := by
  funext p
  by_cases hp : p ∈ s
  · exact hs.eq_of_sum_eq_sum_subtype (hw.2.1.trans hv.2.1.symm) (hw.2.2.trans hv.2.2.symm) p hp
  · rw [hw.1 p hp, hv.1 p hp]

theorem wt_mono {s t : Finset E} (hst : s ⊆ t) {y : E} {w : E → ℝ} (hw : IsWt s y w) :
    IsWt t y w := by
  refine ⟨fun p hp => hw.1 p fun h => hp (hst h), ?_, ?_⟩
  · rw [← Finset.sum_subset hst fun p _ hp => hw.1 p hp]; exact hw.2.1
  · rw [← Finset.sum_subset hst fun p _ hp => by rw [hw.1 p hp, zero_smul]]; exact hw.2.2

theorem exists_wt {s : Finset E} {y : E} (hy : y ∈ convexHull ℝ (s : Set E)) :
    ∃ w, IsWt s y w ∧ ∀ p, 0 ≤ w p := by
  classical
  obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull.1 hy
  refine ⟨fun p => if p ∈ s then w p else 0, ⟨fun p hp => if_neg hp, ?_, ?_⟩, fun p => ?_⟩
  · rw [Finset.sum_congr rfl fun p hp => if_pos hp]; exact hw1
  · rw [Finset.sum_congr rfl fun p hp => show (if p ∈ s then w p else 0) • p = w p • p by
      simp [hp], ← hwy,
      Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  · dsimp only
    split_ifs with hp
    · exact hw0 p hp
    · exact le_rfl

theorem wt_unique (K : SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) {y : E} (hys : y ∈ convexHull ℝ (s : Set E))
    (hyt : y ∈ convexHull ℝ (t : Set E)) {w v : E → ℝ} (hw : IsWt s y w) (hv : IsWt t y v) :
    w = v := by
  classical
  have hy : y ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]; exact ⟨hys, hyt⟩
  obtain ⟨u, hu, -⟩ := exists_wt hy
  exact (wt_unique_face (K.indep hs) hw (wt_mono Finset.inter_subset_left hu)).trans
    (wt_unique_face (K.indep ht) hv (wt_mono Finset.inter_subset_right hu)).symm

theorem exists_cont_wt [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (p : E) :
    ∃ g : E → ℝ, ContinuousOn g (convexHull ℝ (s : Set E)) ∧
      ∀ y ∈ convexHull ℝ (s : Set E), ∀ w, IsWt s y w → w p = g y := by
  classical
  by_cases hp : p ∉ s
  · exact ⟨fun _ => 0, continuousOn_const, fun y _ w hw => hw.1 p hp⟩
  rw [not_not] at hp
  set S := affineSpan ℝ (s : Set E) with hSdef
  have hsS : ∀ q ∈ s, q ∈ S := fun q hq => subset_affineSpan ℝ _ hq
  have : Nonempty S := ⟨⟨p, hsS p hp⟩⟩
  have : Nonempty (s : Set E) := ⟨⟨p, hp⟩⟩
  let f : s → S := fun i => ⟨i, hsS i i.2⟩
  have hf : S.subtype ∘ f = ((↑) : s → E) := rfl
  have hrange : range f = ((↑) : S → E) ⁻¹' (s : Set E) := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rintro ⟨i, rfl⟩
    exact i.2
  let b : AffineBasis s ℝ S :=
    ⟨f, AffineIndependent.of_comp S.subtype (hf ▸ hs), by
      rw [hrange]; exact affineSpan_coe_preimage_eq_top _⟩
  have hb : ∀ i, (b i : E) = i := fun i => rfl
  let g : E → ℝ := fun y => if h : y ∈ S then b.coord ⟨p, hp⟩ ⟨y, h⟩ else 0
  refine ⟨g, ?_, fun y hy w hw => ?_⟩
  · refine ContinuousOn.mono ?_ (convexHull_subset_affineSpan (𝕜 := ℝ) (s : Set E))
    rw [continuousOn_iff_continuous_domRestrict]
    have : (S : Set E).domRestrict g = fun x => b.coord ⟨p, hp⟩ x := by
      funext x
      simp [g, Set.domRestrict]
    rw [this]
    exact continuous_barycentric_coord b _
  have hyS : y ∈ S := convexHull_subset_affineSpan (𝕜 := ℝ) (s : Set E) hy
  let c : E → ℝ := fun q => if hq : q ∈ s then b.coord ⟨q, hq⟩ ⟨y, hyS⟩ else 0
  have hc : ∀ i : s, c i = b.coord i ⟨y, hyS⟩ := fun i => by simp [c, i.2]
  have hcw : IsWt s y c := by
    refine ⟨fun q hq => dif_neg hq, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort s, ← b.sum_coord_apply_eq_one ⟨y, hyS⟩]
      exact Finset.sum_congr rfl fun i _ => hc i
    · have h1 := congrArg S.subtype (b.affineCombination_coord_eq_self ⟨y, hyS⟩)
      rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one _),
        Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one _)] at h1
      rw [← Finset.sum_coe_sort s]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [hc i]
      rfl
  rw [wt_unique_face hs hw hcw]
  simp [c, g, hp, hyS]

open scoped Classical in
/-- the barycentric weights of a point of `|K|` (zero off `|K|`) -/
def lamW (K : SimplicialComplex ℝ E) (y : E) : E → ℝ :=
  if h : ∃ w, ∃ s ∈ K.faces, y ∈ convexHull ℝ (s : Set E) ∧ IsWt s y w ∧ ∀ p, 0 ≤ w p then
    h.choose else 0

theorem lamW_spec (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) : IsWt s y (lamW K y) ∧ ∀ p, 0 ≤ lamW K y p := by
  obtain ⟨w, hw, hw0⟩ := exists_wt hy
  have h : ∃ w, ∃ s ∈ K.faces, y ∈ convexHull ℝ (s : Set E) ∧ IsWt s y w ∧ ∀ p, 0 ≤ w p :=
    ⟨w, s, hs, hy, hw, hw0⟩
  obtain ⟨t, ht, hyt, hwt, -⟩ := h.choose_spec
  have : lamW K y = h.choose := by simp only [lamW, dif_pos h]
  rw [this, wt_unique K ht hs hyt hy hwt hw]
  exact ⟨hw, hw0⟩

end Barycentric

theorem baryCoord : BaryCoord := by
  intro Y
  refine ⟨fun p y => Barycentric.lamW Y.pl.complex y p, fun p => ?_, fun s hs y hy => ?_⟩
  · refine Barycentric.cont_paste Y.pl.complex Y.pl.isCombinatorialManifoldWithBoundary.1 subset_rfl
      _ fun s hs => ?_
    obtain ⟨g, hg, hgw⟩ := Barycentric.exists_cont_wt (Y.pl.complex.indep hs) p
    exact ⟨g, hg, fun x hx => hgw x hx _ (Barycentric.lamW_spec Y.pl.complex hs hx).1⟩
  · obtain ⟨h1, h2⟩ := Barycentric.lamW_spec Y.pl.complex hs hy
    exact ⟨h1.1, h2, h1.2.1, h1.2.2⟩

theorem plCont : PLCont := by
  rintro N k K f ⟨-, T, hT, hTK, hg⟩ j
  refine Barycentric.cont_paste T hT hTK.ge _ fun s hs => ?_
  obtain ⟨g, hg⟩ := hg s hs
  exact ⟨fun x => g x j,
    ((Finsupp.lapply j).toAffineMap.comp g).continuous_of_finiteDimensional.continuousOn,
    fun x hx => by rw [hg x hx]⟩

end DijkgraafWitten

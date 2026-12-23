/-
Links between regular vector fields: the traces of the zeros of nowhere opposite fields.
-/
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.EulerStructure.Correspondence.Trace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Linked vector fields

Consider the regular vector fields on a compact manifold which agree with a given field off a
compact part of the interior.  Two of them are linked by a group of chains when the difference of
the traces of their zeros lies in this group, as soon as the traces are chosen compatibly for
finitely many auxiliary fields.  Fields which agree off a closed set are linked by the chains in a
neighbourhood of this set, and fields which are nowhere opposite off a closed set are linked by
these chains and the boundaries.

## Main definitions

* `VectorFieldTrace.Linked`: linked fields.

## Main results

* `VectorFieldTrace.exists_chains_of_subset_regularOff`: the traces for finitely many fields.
* `VectorFieldTrace.exists_chains_of_linked`: the traces for finitely many links.
* `VectorFieldTrace.linked_of_segment_ne_zero`: nowhere opposite fields.
-/

universe u

open Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- Every neighbourhood of a point of a manifold contains a contractible open neighbourhood. -/
theorem exists_isOpen_contractibleSpace {x : M} {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ ContractibleSpace V := by
  set e := extChartAt I x
  have h1 : e.target ∩ e.symm ⁻¹' W ∈ 𝓝[range I] e x :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds hW))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hmem : ∀ z ∈ e.source ∩ e ⁻¹' Metric.ball (e x) r, e z ∈ Metric.ball (e x) r ∩ range I :=
    fun z hz => ⟨hz.2, extChartAt_target_subset_range x (e.map_source hz.1)⟩
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, fun z hz => ?_, ?_⟩
  · have := (hrW (hmem z hz)).2
    rwa [mem_preimage, e.left_inv hz.1] at this
  · have hc : ContractibleSpace ↥(Metric.ball (e x) r ∩ range I) :=
      ((convex_ball _ _).inter I.convex_range).contractibleSpace
        ⟨e x, Metric.mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
    let h : ↥(e.source ∩ e ⁻¹' Metric.ball (e x) r) ≃ₜ ↥(Metric.ball (e x) r ∩ range I) :=
      { toFun := fun z => ⟨e z, hmem z z.2⟩
        invFun := fun y => ⟨e.symm y, e.map_target (hrW y.2).1, by
          rw [mem_preimage, e.right_inv (hrW y.2).1]
          exact y.2.1⟩
        left_inv := fun z => Subtype.ext (e.left_inv z.2.1)
        right_inv := fun y => Subtype.ext (e.right_inv (hrW y.2).1)
        continuous_toFun :=
          ((continuousOn_extChartAt x).mono inter_subset_left).domRestrict.subtype_mk _
        continuous_invFun := ((continuousOn_extChartAt_symm x).mono fun y hy =>
          (hrW hy).1).domRestrict.subtype_mk _ }
    exact h.contractibleSpace

variable [IsManifold I 1 M] [IsManifold I ∞ M]

/-- The regular fields which agree with `w₀` off the set `C`. -/
def regularOff (w₀ : ∀ x : M, TangentSpace I x) (C : Set M) : Set (∀ x : M, TangentSpace I x) :=
  {w | IsRegular I w ∧ ∀ x ∉ C, w x = w₀ x}

/-- The fields `w` and `w'`, regular and equal to `w₀` off `C`, are linked by the group `N` of
one-chains: for some finite set `T` of such fields and some finitely many pairs of a closed set and
a neighbourhood, whenever chains `c v` join the zeros of the fields `v` of `T` to a common chain `R`
and differ, for fields which agree off one of the closed sets, by chains in its neighbourhood, then
the chains of `w` and `w'` differ by an element of `N`. -/
def Linked (w₀ : ∀ x : M, TangentSpace I x) (C : Set M) (N : Submodule ℤ ((intChains M).X 1))
    (w w' : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ (T : Set (∀ x : M, TangentSpace I x)) (P : Set (Set M × Set M)), T.Finite ∧ P.Finite ∧
    T ⊆ regularOff w₀ C ∧ (∀ p ∈ P, IsClosed p.1 ∧ IsOpen p.2 ∧ p.1 ⊆ p.2) ∧ w ∈ T ∧ w' ∈ T ∧
    ∀ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ v ∈ T, ((intChains M).d 1 0).hom (c v) = R - zeroChain I v) →
      (∀ p ∈ P, ∀ v ∈ T, ∀ v' ∈ T, (∀ x ∉ p.1, v x = v' x) → c v - c v' ∈ carriedChains p.2 1) →
      c w - c w' ∈ N

variable {w₀ w w' w'' : ∀ x : M, TangentSpace I x} {C : Set M}
  {N N' : Submodule ℤ ((intChains M).X 1)}

theorem Linked.mono (h : Linked w₀ C N w w') (hN : N ≤ N') : Linked w₀ C N' w w' := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨T, P, h1, h2, h3, h4, h5, h6, fun R c hc hP => hN (h7 R c hc hP)⟩

theorem Linked.symm (h : Linked w₀ C N w w') : Linked w₀ C N w' w := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨T, P, h1, h2, h3, h4, h6, h5, fun R c hc hP => by
    rw [← neg_sub]
    exact neg_mem (h7 R c hc hP)⟩

theorem Linked.trans (h : Linked w₀ C N w w') (h' : Linked w₀ C N w' w'') :
    Linked w₀ C N w w'' := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, -, h7⟩ := h
  obtain ⟨T', P', h1', h2', h3', h4', -, h6', h7'⟩ := h'
  refine ⟨T ∪ T', P ∪ P', h1.union h1', h2.union h2', union_subset h3 h3',
    fun p hp => hp.elim (h4 p) (h4' p), Or.inl h5, Or.inr h6', fun R c hc hP => ?_⟩
  rw [← sub_add_sub_cancel]
  exact add_mem
    (h7 R c (fun v hv => hc v (Or.inl hv)) fun p hp v hv v' hv' =>
      hP p (Or.inl hp) v (Or.inl hv) v' (Or.inl hv'))
    (h7' R c (fun v hv => hc v (Or.inr hv)) fun p hp v hv v' hv' =>
      hP p (Or.inr hp) v (Or.inr hv) v' (Or.inr hv'))

theorem Linked.refl (hw : w ∈ regularOff w₀ C) : Linked w₀ C N w w :=
  ⟨{w}, ∅, finite_singleton w, finite_empty, singleton_subset_iff.2 hw, by simp, rfl, rfl,
    fun R c _ _ => by rw [sub_self]; exact zero_mem _⟩

/-- Fields which agree off a closed set are linked by the chains in a neighbourhood. -/
theorem linked_of_eq (hw : w ∈ regularOff w₀ C) (hw' : w' ∈ regularOff w₀ C) {K O : Set M}
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) (h : ∀ x ∉ K, w x = w' x) :
    Linked w₀ C (carriedChains O 1) w w' :=
  ⟨{w, w'}, {(K, O)}, by simp, finite_singleton _, by
    rintro v (rfl | rfl)
    exacts [hw, hw'], by
    rintro _ rfl
    exact ⟨hK, hO, hKO⟩, by simp, by simp, fun R c _ hP => hP _ rfl w (by simp) w' (by simp) h⟩

/-- Fields with the same zeros and indices which agree off a closed subset of a contractible open
set are linked by the boundaries. -/
theorem linked_of_eq_of_contractible (hw : w ∈ regularOff w₀ C) (hw' : w' ∈ regularOff w₀ C)
    {K V : Set M} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) [ContractibleSpace V]
    (h : ∀ x ∉ K, w x = w' x) (h0 : zeroChain I w = zeroChain I w') :
    Linked w₀ C (LinearMap.range ((intChains M).d 2 1).hom) w w' :=
  ⟨{w, w'}, {(K, V)}, by simp, finite_singleton _, by
    rintro v (rfl | rfl)
    exacts [hw, hw'], by
    rintro _ rfl
    exact ⟨hK, hV, hKV⟩, by simp, by simp, fun R c hc hP =>
      mem_range_of_mem_carriedChains (hP _ rfl w (by simp) w' (by simp) h) (by
        rw [map_sub, hc w (by simp), hc w' (by simp), h0, sub_self])⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The traces for finitely many fields.**  Finitely many regular fields which are equal off a
compact part of the interior have chains which join their zeros to a common chain and differ, for
fields which agree off a closed set, by chains in a given neighbourhood of this set. -/
theorem exists_chains_of_subset_regularOff (hC : IsCompact C) (hCi : C ⊆ I.interior M)
    {T : Set (∀ x : M, TangentSpace I x)} {P : Set (Set M × Set M)} (hT : T.Finite) (hP : P.Finite)
    (hreg : T ⊆ regularOff w₀ C) (hPo : ∀ p ∈ P, IsClosed p.1 ∧ IsOpen p.2 ∧ p.1 ⊆ p.2) :
    ∃ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ v ∈ T, ((intChains M).d 1 0).hom (c v) = R - zeroChain I v) ∧
      ∀ p ∈ P, ∀ v ∈ T, ∀ v' ∈ T, (∀ x ∉ p.1, v x = v' x) → c v - c v' ∈ carriedChains p.2 1 := by
  have : Finite P := hP
  obtain ⟨Φ, c, h1, h2, h3, h4, h5⟩ := exists_trace_on (I := I) (K := fun p : P => p.1.1)
    (O := fun p => p.1.2) (fun p => (hPo p p.2).1) (fun p => (hPo p p.2).2.1)
    (fun p => (hPo p p.2).2.2) hC hCi T hT fun v hv => (hreg hv).1
  -- the common field in the end
  have hΦ : ∀ v ∈ T, ∀ v' ∈ T, Φ v = Φ v' := fun v hv v' hv' => by
    funext x
    by_cases hx : x ∈ C
    · exact h4 v hv v' hv' x hx
    · exact h3 v hv v' hv' x (((hreg hv).2 x hx).trans ((hreg hv').2 x hx).symm)
  rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, 0, by simp, by simp⟩
  · exact ⟨zeroChain I (Φ v₀), c, fun v hv => by rw [h2 v hv, hΦ v hv _ hv₀],
      fun p hp => h5 ⟨p, hp⟩⟩

/-- **The traces for finitely many links.** -/
theorem exists_chains_of_linked (hC : IsCompact C) (hCi : C ⊆ I.interior M) {ι : Type*} [Finite ι]
    {w w' : ι → ∀ x : M, TangentSpace I x} {N : ι → Submodule ℤ ((intChains M).X 1)}
    (h : ∀ i, Linked w₀ C (N i) (w i) (w' i)) :
    ∃ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1), ∀ i,
      ((intChains M).d 1 0).hom (c (w i)) = R - zeroChain I (w i) ∧
      ((intChains M).d 1 0).hom (c (w' i)) = R - zeroChain I (w' i) ∧ c (w i) - c (w' i) ∈ N i := by
  choose T P hT hP hreg hPo hw hw' hN using h
  obtain ⟨R, c, hR, hc⟩ := exists_chains_of_subset_regularOff hC hCi (finite_iUnion hT)
    (finite_iUnion hP) (iUnion_subset hreg) fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact hPo i p hi
  exact ⟨R, c, fun i => ⟨hR _ (mem_iUnion.2 ⟨i, hw i⟩), hR _ (mem_iUnion.2 ⟨i, hw' i⟩),
    hN i R c (fun v hv => hR v (mem_iUnion.2 ⟨i, hv⟩)) fun p hp v hv v' hv' =>
      hc p (mem_iUnion.2 ⟨i, hp⟩) v (mem_iUnion.2 ⟨i, hv⟩) v' (mem_iUnion.2 ⟨i, hv'⟩)⟩⟩

/-- **Nowhere opposite fields are linked.**  If the segments between the values of two fields do
not meet zero off a closed set, then the fields are linked by the boundaries and the chains in a
neighbourhood of this set. -/
theorem linked_of_segment_ne_zero (hC : IsCompact C) (hw : w ∈ regularOff w₀ C)
    (hw' : w' ∈ regularOff w₀ C) {K O : Set M} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (h : ∀ x ∉ K, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • w x + t • w' x ≠ 0) :
    Linked w₀ C (LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains O 1) w w' := by
  obtain ⟨χ, hχ0, hχ1, hχI⟩ : ∃ χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ᶠ x in 𝓝ˢ K, χ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ (Oᶜ), χ x = 1) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨v, hv, hKv, hvO⟩ := normal_exists_closure_subset hK hO hKO
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hv.isClosed_compl
      (fun _ : Unit => Kᶜ) (fun _ => hK.isOpen_compl)
      fun x hx => mem_iUnion.2 ⟨(), fun h => hx (hKv h)⟩
    refine ⟨ρ (), ?_, ?_, fun x => ⟨ρ.nonneg () x, ρ.le_one () x⟩⟩
    · filter_upwards [(isClosed_tsupport (ρ ())).isOpen_compl.mem_nhdsSet.2
        fun x hx hx' => hρ () hx' hx] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hvO)]
        with x hx
      have hxv : x ∈ vᶜ := fun h => hx (subset_closure h)
      exact (finsum_unique fun i => ρ i x).symm.trans (ρ.sum_eq_one hxv)
  -- the fields between `w` and `w'`
  let G : (M → ℝ) → ∀ x : M, TangentSpace I x := fun f x =>
    (1 - f x * χ x) • w x + (f x * χ x) • w' x
  have hGK : ∀ f, ∀ x ∈ K, ∀ᶠ z in 𝓝 x, G f z = w z := fun f x hx => by
    filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hx)] with z hz
    simp [G, hz]
  have hGne : ∀ f : M → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∀ x ∉ K, G f x ≠ 0 := fun f hf x hx =>
    h x hx _ ⟨mul_nonneg (hf x).1 (hχI x).1, mul_le_one₀ (hf x).2 (hχI x).1 (hχI x).2⟩
  have hGr : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      G f ∈ regularOff w₀ C := fun f hfs hf => by
    have hz : ∀ x, G f x = 0 → x ∈ K := fun x hx => by_contra fun hxK => hGne f hf x hxK hx
    refine ⟨⟨?_, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · exact ((contMDiff_const.sub (hfs.mul χ.contMDiff)).smul_section hw.1.contMDiff).add_section
        ((hfs.mul χ.contMDiff).smul_section hw'.1.contMDiff)
    · exact hw.1.isInteriorPoint x ((hGK f x (hz x hx)).self_of_nhds ▸ hx)
    · rw [index_congr (hGK f x (hz x hx))]
      exact hw.1.index_ne_zero x ((hGK f x (hz x hx)).self_of_nhds ▸ hx)
    · simp only [G]
      rw [hw.2 x hx, hw'.2 x hx, ← add_smul, sub_add_cancel, one_smul]
  have hGz : ∀ f : M → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) → zeroChain I (G f) = zeroChain I w :=
    fun f hf => finsum_congr fun x => by
      by_cases hx : x ∈ K
      · rw [index_congr (hGK f x hx)]
      · rw [index_eq_zero (hGne f hf x hx), index_eq_zero]
        simpa using h x hx 0 ⟨le_rfl, zero_le_one⟩
  -- the fields are moved over one small set after the other
  have key := hC.induction_on (p := fun s => ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
    (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, f x ≤ g x) ∧ (∀ x ∈ s, g x = 1) ∧
        Linked w₀ C (LinearMap.range ((intChains M).d 2 1).hom) (G f) (G g))
    (fun f hfs hf => ⟨f, hfs, hf, fun _ => le_rfl, fun _ h => h.elim, .refl (hGr f hfs hf)⟩)
    (fun s t hst ht f hfs hf => by
      obtain ⟨g, h1, h2, h3, h4, h5⟩ := ht f hfs hf
      exact ⟨g, h1, h2, h3, fun x hx => h4 x (hst hx), h5⟩)
    (fun s t hs ht f hfs hf => by
      obtain ⟨g, h1, h2, h3, h4, h5⟩ := hs f hfs hf
      obtain ⟨g', h1', h2', h3', h4', h5'⟩ := ht g h1 h2
      refine ⟨g', h1', h2', fun x => (h3 x).trans (h3' x), fun x hx => ?_, h5.trans h5'⟩
      rcases hx with hx | hx
      · exact le_antisymm (h2' x).2 ((h4 x hx).symm.le.trans (h3' x))
      · exact h4' x hx)
    (fun x₀ _ => by
      obtain ⟨V, hV, hxV, -, hVc⟩ := exists_isOpen_contractibleSpace (I := I) (x := x₀) univ_mem
      obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
        (hV.mem_nhds hxV)
      refine ⟨{x | b x = 1}, nhdsWithin_le_nhds b.eventuallyEq_one, fun f hfs hf => ?_⟩
      have hg : ∀ x, f x + b x * (1 - f x) ∈ Icc (0 : ℝ) 1 := fun x => by
        have := hf x
        have := b.nonneg (x := x)
        have := b.le_one (x := x)
        constructor <;> nlinarith [(hf x).1, (hf x).2]
      have hgs : ContMDiff I 𝓘(ℝ) ∞ fun x => f x + b x * (1 - f x) :=
        hfs.add (b.contMDiff.mul (contMDiff_const.sub hfs))
      refine ⟨_, hgs, hg, fun x => ?_, fun x hx => ?_, ?_⟩
      · have := mul_nonneg (b.nonneg (x := x)) (sub_nonneg.2 (hf x).2)
        linarith
      · rw [show b x = 1 from hx]
        ring
      · refine linked_of_eq_of_contractible (hGr f hfs hf) (hGr _ hgs hg) (isClosed_tsupport b) hV
          hb
          (fun x hx => ?_) ((hGz f hf).trans (hGz _ hg).symm)
        simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_mul, add_zero])
  obtain ⟨g, h1, h2, -, h4, h5⟩ := key (fun _ => 0) contMDiff_const fun _ => ⟨le_rfl, zero_le_one⟩
  have h0 : G (fun _ => 0) = w := funext fun x => by simp [G]
  rw [h0] at h5
  obtain ⟨N, hN, hON, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine (h5.mono le_sup_left).trans ((linked_of_eq (hGr g h1 h2) hw' (K := Nᶜ) hN.isClosed_compl hO
    (compl_subset_comm.1 hON) fun x hx => ?_).mono le_sup_right)
  have hχx : χ x = 1 := hNχ (not_not.1 hx)
  by_cases hxC : x ∈ C
  · simp [G, hχx, h4 x hxC]
  · rw [(hGr g h1 h2).2 x hxC, hw'.2 x hxC]

end VectorFieldTrace

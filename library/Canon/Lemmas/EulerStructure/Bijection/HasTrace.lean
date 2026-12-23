/-
Traces of the zeros between two regular vector fields, modulo boundaries in an open set.
-/
import Canon.Lemmas.EulerStructure.Bijection.CarriedBoundaries
import Canon.Lemmas.EulerStructure.Correspondence.Linked

/-!
# Traces between regular vector fields

Two regular vector fields on a compact manifold which agree off a compact part of an open set `A` in
the interior have a trace: the chain in `A` which joins the zeros of the first field to those of the
second one when the fields are made equal to each other in small steps.  It is determined up to the
boundaries in `A`.

## Main definitions

* `VectorFieldTrace.HasTrace`: the traces, modulo a group of chains.

## Main results

* `VectorFieldTrace.HasTrace.sub_mem`: the trace is unique.
* `VectorFieldTrace.exists_hasTrace`: the trace exists.
-/

universe u

open Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {w₀ w w' w'' : ∀ x : M, TangentSpace I x} {C C' : Set M}
  {N N' : Submodule ℤ ((intChains M).X 1)} {t t' : (intChains M).X 1}

/-- The chain `t` is a trace from `w` to `w'` modulo the group `N` of one-chains, among the regular
fields which are equal to `w₀` off `C`: for some finite set `T` of such fields and some finitely
many pairs of a closed set and a neighbourhood, whenever chains `c v` join the zeros of the fields
`v` of `T` to a common chain `R` and differ, for fields which agree off one of the closed sets, by
chains in its neighbourhood, then the difference of the chains of `w` and `w'` is `t` modulo `N`. -/
def HasTrace (w₀ : ∀ x : M, TangentSpace I x) (C : Set M) (N : Submodule ℤ ((intChains M).X 1))
    (w w' : ∀ x : M, TangentSpace I x) (t : (intChains M).X 1) : Prop :=
  ∃ (T : Set (∀ x : M, TangentSpace I x)) (P : Set (Set M × Set M)), T.Finite ∧ P.Finite ∧
    T ⊆ regularOff w₀ C ∧ (∀ p ∈ P, IsClosed p.1 ∧ IsOpen p.2 ∧ p.1 ⊆ p.2) ∧ w ∈ T ∧ w' ∈ T ∧
    ∀ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ v ∈ T, ((intChains M).d 1 0).hom (c v) = R - zeroChain I v) →
      (∀ p ∈ P, ∀ v ∈ T, ∀ v' ∈ T, (∀ x ∉ p.1, v x = v' x) → c v - c v' ∈ carriedChains p.2 1) →
      c w - c w' - t ∈ N

/-- Linked fields are those with the trace `0`. -/
theorem linked_iff_hasTrace : Linked w₀ C N w w' ↔ HasTrace w₀ C N w w' 0 := by
  simp only [Linked, HasTrace, sub_zero]

/-- Fields are the same off a larger set. -/
theorem regularOff_mono (h : C ⊆ C') : regularOff w₀ C ⊆ regularOff w₀ C' :=
  fun _ hw => ⟨hw.1, fun x hx => hw.2 x fun hx' => hx (h hx')⟩

namespace HasTrace

/-- The group and the set may be enlarged. -/
theorem mono (h : HasTrace w₀ C N w w' t) (hN : N ≤ N') (hC : C ⊆ C') :
    HasTrace w₀ C' N' w w' t := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨T, P, h1, h2, h3.trans (regularOff_mono hC), h4, h5, h6,
    fun R c hc hP => hN (h7 R c hc hP)⟩

/-- The trace may be changed by an element of the group. -/
theorem congr (h : HasTrace w₀ C N w w' t) (ht : t - t' ∈ N) : HasTrace w₀ C N w w' t' := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨T, P, h1, h2, h3, h4, h5, h6, fun R c hc hP => ?_⟩
  have := add_mem (h7 R c hc hP) ht
  rwa [sub_add_sub_cancel] at this

/-- The trivial trace. -/
theorem refl (hw : w ∈ regularOff w₀ C) : HasTrace w₀ C N w w 0 :=
  linked_iff_hasTrace.1 (.refl hw)

/-- The trace from the second field to the first. -/
theorem symm (h : HasTrace w₀ C N w w' t) : HasTrace w₀ C N w' w (-t) := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨T, P, h1, h2, h3, h4, h6, h5, fun R c hc hP => ?_⟩
  have h8 : c w' - c w - -t = -(c w - c w' - t) := by abel
  rw [h8]
  exact neg_mem (h7 R c hc hP)

/-- Traces are added. -/
theorem trans (h : HasTrace w₀ C N w w' t) (h' : HasTrace w₀ C N w' w'' t') :
    HasTrace w₀ C N w w'' (t + t') := by
  obtain ⟨T, P, h1, h2, h3, h4, h5, -, h7⟩ := h
  obtain ⟨T', P', h1', h2', h3', h4', -, h6', h7'⟩ := h'
  refine ⟨T ∪ T', P ∪ P', h1.union h1', h2.union h2', union_subset h3 h3',
    fun p hp => hp.elim (h4 p) (h4' p), Or.inl h5, Or.inr h6', fun R c hc hP => ?_⟩
  have := add_mem
    (h7 R c (fun v hv => hc v (Or.inl hv)) fun p hp v hv v' hv' =>
      hP p (Or.inl hp) v (Or.inl hv) v' (Or.inl hv'))
    (h7' R c (fun v hv => hc v (Or.inr hv)) fun p hp v hv v' hv' =>
      hP p (Or.inr hp) v (Or.inr hv) v' (Or.inr hv'))
  have h8 : c w - c w' - t + (c w' - c w'' - t') = c w - c w'' - (t + t') := by abel
  rwa [h8] at this

/-- Fields which agree off a closed subset of a contractible open set have, in this set, every trace
with the right boundary. -/
theorem of_contractibleSpace (hw : w ∈ regularOff w₀ C) (hw' : w' ∈ regularOff w₀ C) {K V : Set M}
    (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) [ContractibleSpace V]
    (h : ∀ x ∉ K, w x = w' x) (ht : t ∈ carriedChains V 1)
    (hdt : ((intChains M).d 1 0).hom t = zeroChain I w' - zeroChain I w) :
    HasTrace w₀ C (carriedBoundaries V) w w' t := by
  refine ⟨{w, w'}, {(K, V)}, by simp, finite_singleton _, ?_, ?_, by simp, by simp,
    fun R c hc hP => ?_⟩
  · rintro v (rfl | rfl)
    exacts [hw, hw']
  · rintro _ rfl
    exact ⟨hK, hV, hKV⟩
  · refine mem_carriedBoundaries_of_contractibleSpace
      (sub_mem (hP _ rfl w (by simp) w' (by simp) h) ht) ?_
    rw [map_sub, map_sub, hc w (by simp), hc w' (by simp), hdt]
    abel

end HasTrace

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The chains for finitely many traces.** -/
theorem exists_chains_of_hasTrace (hC : IsCompact C) (hCi : C ⊆ I.interior M) {ι : Type*}
    [Finite ι] {w w' : ι → ∀ x : M, TangentSpace I x} {N : ι → Submodule ℤ ((intChains M).X 1)}
    {t : ι → (intChains M).X 1} (h : ∀ i, HasTrace w₀ C (N i) (w i) (w' i) (t i)) :
    ∃ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1), ∀ i,
      ((intChains M).d 1 0).hom (c (w i)) = R - zeroChain I (w i) ∧
      ((intChains M).d 1 0).hom (c (w' i)) = R - zeroChain I (w' i) ∧
      c (w i) - c (w' i) - t i ∈ N i := by
  choose T P hT hP hreg hPo hw hw' hN using h
  obtain ⟨R, c, hR, hc⟩ := exists_chains_of_subset_regularOff hC hCi (finite_iUnion hT)
    (finite_iUnion hP) (iUnion_subset hreg) fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact hPo i p hi
  exact ⟨R, c, fun i => ⟨hR _ (mem_iUnion.2 ⟨i, hw i⟩), hR _ (mem_iUnion.2 ⟨i, hw' i⟩),
    hN i R c (fun v hv => hR v (mem_iUnion.2 ⟨i, hv⟩)) fun p hp v hv v' hv' =>
      hc p (mem_iUnion.2 ⟨i, hp⟩) v (mem_iUnion.2 ⟨i, hv⟩) v' (mem_iUnion.2 ⟨i, hv'⟩)⟩⟩

namespace HasTrace

/-- **The trace is unique** modulo the group. -/
theorem sub_mem (hC : IsCompact C) (hCi : C ⊆ I.interior M) (h : HasTrace w₀ C N w w' t)
    (h' : HasTrace w₀ C N w w' t') : t - t' ∈ N := by
  obtain ⟨R, c, hc⟩ := exists_chains_of_hasTrace hC hCi (w := fun _ => w) (w' := fun _ => w')
    (N := fun _ => N) (t := fun b : Bool => cond b t t') (Bool.forall_bool.2 ⟨h', h⟩)
  have := Submodule.sub_mem N (hc false).2.2 (hc true).2.2
  rwa [sub_sub_sub_cancel_left] at this

/-- The boundary of the trace is the difference of the zeros. -/
theorem d_eq (hC : IsCompact C) (hCi : C ⊆ I.interior M) {A : Set M}
    (h : HasTrace w₀ C (carriedBoundaries A) w w' t) :
    ((intChains M).d 1 0).hom t = zeroChain I w' - zeroChain I w := by
  obtain ⟨R, c, hc⟩ := exists_chains_of_hasTrace hC hCi fun _ : Unit => h
  obtain ⟨h1, h2, h3⟩ := hc ()
  have h4 := d_eq_zero_of_mem_carriedBoundaries h3
  rw [map_sub, map_sub, h1, h2, sub_eq_zero] at h4
  rw [← h4]
  abel

end HasTrace

/-- Regular fields which agree off a compact subset of a contractible open set, inside a chart, have
a trace in this set. -/
theorem exists_hasTrace_of_contractibleSpace (hw : w ∈ regularOff w₀ C)
    (hw' : w' ∈ regularOff w₀ C) {K V : Set M} {x₀ : M} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) [ContractibleSpace V] (hKc : K ⊆ (extChartAt I x₀).source)
    (hKi : K ⊆ I.interior M) (h : ∀ x ∉ K, w x = w' x) :
    ∃ t ∈ carriedChains V 1, HasTrace w₀ C (carriedBoundaries V) w w' t := by
  have hVc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨F, hF⟩ := exists_chain_of_finsum_eq_zero hVc
  have hfin : ∀ v : ∀ x : M, TangentSpace I x, IsRegular I v →
      (Function.support (index I v)).Finite := fun v hv =>
    hv.finite_zeros.subset fun x hx => by_contra fun h0 => hx (index_eq_zero h0)
  obtain ⟨h1, h2⟩ := hF (fun x => index I w' x - index I w x)
    (((hfin _ hw'.1).union (hfin _ hw.1)).subset (Function.support_sub _ _))
    (fun x hx => hKV (by_contra fun hxK => hx (sub_eq_zero.2 (index_congr (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with z hz using (h z hz).symm)))))
    (hw.1.finsum_index_eq hw'.1 hK hKc hKi h)
  refine ⟨_, h1, .of_contractibleSpace hw hw' hK.isClosed hV hKV h h1 (h2.trans ?_)⟩
  rw [zeroChain, zeroChain, ← finsum_sub_distrib]
  · exact finsum_congr fun x => (sub_zsmul _ _ _).trans (sub_eq_add_neg _ _).symm
  · exact (hfin _ hw'.1).subset fun x hx h => hx (by
      show index I w' x • pointChain x = 0
      rw [show index I w' x = 0 from h, zero_zsmul])
  · exact (hfin _ hw.1).subset fun x hx h => hx (by
      show index I w x • pointChain x = 0
      rw [h, zero_zsmul])

/-- **The trace exists** for regular fields which agree off a compact subset of an open set. -/
theorem exists_hasTrace (hCi : C ⊆ I.interior M) (hw : w ∈ regularOff w₀ C)
    (hw' : w' ∈ regularOff w₀ C) {K A : Set M} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A)
    (hAC : A ⊆ C) (h : ∀ x ∉ K, w x = w' x) :
    ∃ t ∈ carriedChains A 1, HasTrace w₀ C (carriedBoundaries A) w w' t := by
  -- the fields are made equal over one small set after the other
  have key := hK.induction_on (p := fun s => ∀ w ∈ regularOff w₀ C, ∀ w' ∈ regularOff w₀ C,
    ∃ v ∈ regularOff w₀ C, ∃ v' ∈ regularOff w₀ C, (∀ x, w x = w' x → v x = v' x) ∧
      (∀ x ∈ s, v x = v' x) ∧ (∃ t ∈ carriedChains A 1,
        HasTrace w₀ C (carriedBoundaries A) w v t) ∧
      ∃ t ∈ carriedChains A 1, HasTrace w₀ C (carriedBoundaries A) w' v' t)
    (fun w hw w' hw' => ⟨w, hw, w', hw', fun _ h => h, fun _ h => h.elim,
      ⟨0, zero_mem _, .refl hw⟩, 0, zero_mem _, .refl hw'⟩)
    (fun s t hst ht w hw w' hw' => by
      obtain ⟨v, hv, v', hv', h1, h2, h3⟩ := ht w hw w' hw'
      exact ⟨v, hv, v', hv', h1, fun x hx => h2 x (hst hx), h3⟩)
    (fun s t hs ht w hw w' hw' => by
      obtain ⟨v, hv, v', hv', h1, h2, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := hs w hw w' hw'
      obtain ⟨z, hz, z', hz', h1', h2', ⟨a₁, ha₁, ha₁'⟩, b₁, hb₁, hb₁'⟩ := ht v hv v' hv'
      exact ⟨z, hz, z', hz', fun x hx => h1' x (h1 x hx),
        fun x hx => hx.elim (fun hx => h1' x (h2 x hx)) (h2' x),
        ⟨_, add_mem ha ha₁, ha'.trans ha₁'⟩, _, add_mem hb hb₁, hb'.trans hb₁'⟩)
    (fun x₀ hx₀ => by
      obtain ⟨V, hV, hxV, hVA, hVc⟩ := exists_isOpen_contractibleSpace (I := I)
        (hA.mem_nhds (hKA hx₀))
      obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
        (hV.mem_nhds hxV)
      refine ⟨{x | f x = 1}, nhdsWithin_le_nhds f.eventuallyEq_one, fun w hw w' hw' => ?_⟩
      have hfi : tsupport f ⊆ I.interior M := hf.trans (hVA.trans (hAC.trans hCi))
      obtain ⟨s, hs⟩ := exists_isRegular_replace (S := {w, w'}) (by simp)
        (by rintro v (rfl | rfl); exacts [hw.1, hw'.1]) f.contMDiff (fun x => f.nonneg)
        f.tsupport_subset_extChartAt_source hfi
      have hoff : ∀ v : ∀ x : M, TangentSpace I x, ∀ x ∉ tsupport f, v x = replace I x₀ f s v x :=
        fun v x hx => (replace_of_eq_zero (image_eq_zero_of_notMem_tsupport hx)).symm
      have hstep : ∀ v ∈ ({w, w'} : Set (∀ x : M, TangentSpace I x)), v ∈ regularOff w₀ C →
          replace I x₀ f s v ∈ regularOff w₀ C ∧ ∃ t ∈ carriedChains A 1,
            HasTrace w₀ C (carriedBoundaries A) v (replace I x₀ f s v) t := fun v hvS hv => by
        have hr : replace I x₀ f s v ∈ regularOff w₀ C := ⟨hs v hvS, fun x hx =>
          (hoff v x fun h => hx (hAC (hVA (hf h)))).symm.trans (hv.2 x hx)⟩
        obtain ⟨t, ht, ht'⟩ := exists_hasTrace_of_contractibleSpace hv hr
          (isClosed_tsupport f).isCompact hV hf f.tsupport_subset_extChartAt_source hfi (hoff v)
        exact ⟨hr, t, carriedChains_mono hVA ht, ht'.mono (carriedBoundaries_mono hVA) subset_rfl⟩
      obtain ⟨h1, h2⟩ := hstep w (by simp) hw
      obtain ⟨h1', h2'⟩ := hstep w' (by simp) hw'
      refine ⟨_, h1, _, h1', fun x hx => ?_, fun x hx => ?_, h2, h2'⟩
      · simp only [replace, hx]
      · exact (replace_of_eq_one hx).trans (replace_of_eq_one hx).symm)
  obtain ⟨v, hv, v', hv', h1, h2, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := key w hw w' hw'
  obtain rfl : v = v' := funext fun x => by
    by_cases hx : x ∈ K
    exacts [h2 x hx, h1 x (h x hx)]
  exact ⟨_, add_mem ha (neg_mem hb), ha'.trans hb'.symm⟩

end VectorFieldTrace

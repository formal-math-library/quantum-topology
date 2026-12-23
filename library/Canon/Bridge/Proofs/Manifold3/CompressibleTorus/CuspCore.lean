/-
The compact core of a hyperbolic 3-manifold of finite volume, bounded by bicollared tori.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.PinchedFilling.HoroballFilling

/-!
# Compact cores bounded by tori

A complete hyperbolic 3-manifold of finite volume whose group preserves orientation is exhausted
by connected compact cores whose frontiers are bicollared tori, and every such core is a
deformation retract of the manifold: the cusps are products of a torus and a ray, and the rays
are pushed down to the height of the tori.

## Main results

* `Manifold3.CompressibleTorus.exists_fillingData_core`
* `Manifold3.CompressibleTorus.exists_torus_bounded_core`
-/

noncomputable section

open Set Topology Function
open Hyperbolic (CompleteStructure orientationPreserving)
open scoped unitInterval

universe u

namespace Manifold3.CompressibleTorus

/-- A map is continuous on the range of an embedding when its composite with it is continuous. -/
theorem continuousOn_range_of_comp {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {e : α → β} (he : IsInducing e) {f : β → γ} (hf : Continuous (f ∘ e)) :
    ContinuousOn f (range e) := by
  rintro _ ⟨z, rfl⟩
  rw [ContinuousWithinAt, ← he.map_nhds_eq, Filter.tendsto_map'_iff]
  exact hf.tendsto z

/-- A strictly increasing reparametrisation of the line by an interval of height at least one
around a height `T ≥ 2`. -/
theorem exists_height_slab {T : ℝ} (hT : 2 ≤ T) :
    ∃ φ : ℝ → Ici (1 : ℝ), IsEmbedding φ ∧ (φ 0 : ℝ) = T ∧ (∀ s, (φ s : ℝ) ≤ T ↔ s ≤ 0) ∧
      ∃ a b : ℝ, 1 < a ∧ range φ = {t : Ici (1 : ℝ) | a < (t : ℝ) ∧ (t : ℝ) < b} := by
  have hmono : StrictMono fun s => T + Real.arctan s / 4 := fun s t hst => by
    have := Real.arctan_strictMono hst
    dsimp only
    linarith
  have hlt : ∀ s, T - Real.pi / 8 < T + Real.arctan s / 4 ∧
      T + Real.arctan s / 4 < T + Real.pi / 8 := fun s => by
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.neg_pi_div_two_lt_arctan s
    constructor <;> linarith
  have hpi := Real.pi_lt_d2
  have hemb : IsEmbedding fun s => T + Real.arctan s / 4 :=
    hmono.isEmbedding_of_ordConnected (isPreconnected_range (by fun_prop)).ordConnected
  refine ⟨fun s => ⟨T + Real.arctan s / 4, mem_Ici.2 (by have := (hlt s).1; linarith)⟩,
    hemb.codRestrict _ _, by simp, fun s => ?_, T - Real.pi / 8, T + Real.pi / 8, by linarith, ?_⟩
  · constructor
    · intro h
      by_contra hs
      have := Real.arctan_strictMono (not_le.1 hs)
      rw [Real.arctan_zero] at this
      dsimp only at h
      linarith
    · intro h
      have := Real.arctan_strictMono.monotone h
      rw [Real.arctan_zero] at this
      dsimp only
      linarith
  · ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact hlt s
    · rintro ⟨h1, h2⟩
      refine ⟨Real.tan (4 * ((t : ℝ) - T)), Subtype.ext ?_⟩
      show T + Real.arctan (Real.tan (4 * ((t : ℝ) - T))) / 4 = t
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring

variable {X : Type u} [TopologicalSpace X]

/-- **Cusps out of the way of a compact set.** A complete hyperbolic structure of finite volume
with orientation preserving group has charts of all its cusps whose core at height two is compact
and holds a given compact set. -/
theorem exists_fillingData_core (S : CompleteStructure X) (hΓ : S.Γ ≤ orientationPreserving)
    (hS : S.volume < ⊤) {K : Set X} (hK : IsCompact K) :
    ∃ (k : ℕ) (D : S.FillingData (Fin k)), IsCompact (D.core 2) ∧ K ⊆ D.core 2 := by
  have := S.metrizableSpace
  obtain ⟨k, ⟨B⟩⟩ := S.exists_cuspBasis_of_le hΓ hS
  obtain ⟨g₀, a₀, b₀, hab₀, hm₀, hl₀, hsep, K₀, hK₀, hcov⟩ := B.isCuspBasis
  have hsys : ∀ c : ℝ, ∀ hc : 1 < c,
      B.IsHoroballSystem fun i => g₀ i * Hyperbolic.dilationMatrix c (one_pos.trans hc) :=
    fun c hc => S.closed_cusps_mul_dilationMatrix hab₀ hm₀ hl₀ hsep hK₀ hcov (fun _ => c)
      fun _ => hc
  have hcharts : ∀ c : ℝ, ∀ hc : 1 < c, ∃ ch : Fin k → S.CuspChart,
      Pairwise (Function.onFun Disjoint fun i => range (ch i).E) ∧
      (∀ (i : Fin k) (J : Set ℝ), (ch i).E '' {q | (q.2.2 : ℝ) ∈ J} = S.proj ''
        ((fun P : Hyperbolic.UpperHalfSpace =>
          (g₀ i * Hyperbolic.dilationMatrix c (one_pos.trans hc)) • P) ''
          {P | 1 ≤ P.t ∧ P.t ∈ J})) ∧
      IsCompact {x : X | ∀ i, x ∉ (ch i).E '' {q | (2 : ℝ) < (q.2.2 : ℝ)}} := fun c hc => by
    have hg := hsys c hc
    have hab := hg.1
    choose a b hli hm hl using hab
    obtain ⟨ch, hdisj, hlevel, -, -, hcompact⟩ := hg.exists_cuspChart_family hli hm hl ∅
      (fun _ => (1, 0)) (fun i hi => absurd hi (notMem_empty i))
      (fun i => absurd i.2 (notMem_empty _)) (fun i => absurd i.2 (notMem_empty _))
    exact ⟨ch, hdisj, hlevel, hcompact 2 one_le_two⟩
  obtain ⟨ch, hdisj, hlevel, -⟩ := hcharts 2 one_lt_two
  let E : Fin k → Circle × Circle × Ici (1 : ℝ) → X := fun i => (ch i).E
  have hE : ∀ i, IsClosedEmbedding (E i) := fun i => (ch i).isClosedEmbedding
  have hEE : ∀ {i j q q'}, E i q = E j q' → i = j ∧ q = q' := fun {i j q q'} h =>
    (CompleteStructure.FillingData.mk ch hdisj).eq_of_apply_eq h
  have hhigh : ∀ (i : Fin k) (t : ℝ), IsClosed (E i '' {q | t ≤ (q.2.2 : ℝ)}) := fun i t =>
    (hE i).isClosedMap _ (isClosed_le continuous_const (by fun_prop))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ K, ∀ i, x ∉ E i '' {q | (n : ℝ) ≤ (q.2.2 : ℝ)} := by
    obtain ⟨n, hn⟩ := hK.elim_directed_cover
      (fun n : ℕ => (⋃ i, E i '' {q | (n : ℝ) ≤ (q.2.2 : ℝ)})ᶜ)
      (fun n => (isClosed_iUnion_of_finite fun i => hhigh i n).isOpen_compl)
      (fun x _ => by
        by_cases hx : ∃ i, x ∈ range (E i)
        · obtain ⟨i, q, rfl⟩ := hx
          obtain ⟨n, hn⟩ := exists_nat_gt (q.2.2 : ℝ)
          refine mem_iUnion.2 ⟨n, fun h => ?_⟩
          obtain ⟨j, q', hq', h'⟩ := mem_iUnion.1 h
          obtain ⟨rfl, rfl⟩ := hEE h'
          exact absurd (lt_of_le_of_lt hq' hn) (lt_irrefl _)
        · refine mem_iUnion.2 ⟨0, fun h => hx ?_⟩
          obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h
          exact ⟨i, q, hq⟩)
      (directed_of_isDirected_le fun m n hmn => compl_subset_compl.2 (iUnion_mono fun i =>
        image_mono fun q hq => mem_ofPred.2 (le_trans (Nat.cast_le.2 hmn) (mem_ofPred.1 hq))))
    exact ⟨n, fun x hx i hi => hn hx (mem_iUnion.2 ⟨i, hi⟩)⟩
  let m : ℝ := max (n : ℝ) 1 + 1
  have hm1 : 1 < m := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have h2m : 1 < 2 * m := by linarith
  obtain ⟨ch', hdisj', hlevel', hcompact'⟩ := hcharts (2 * m) h2m
  refine ⟨k, ⟨ch', hdisj'⟩, hcompact', fun x hx i hxi => hn x hx i ?_⟩
  obtain ⟨_, ⟨P, ⟨-, hP⟩, rfl⟩, rfl⟩ := (hlevel' i (Ioi 2)).subset hxi
  refine (hlevel i (Ici (n : ℝ))).superset ⟨_,
    ⟨Hyperbolic.dilationMatrix m (one_pos.trans hm1) • P, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [Hyperbolic.dilationMatrix_smul_t]
    nlinarith [mem_Ioi.1 hP]
  · rw [mem_Ici, Hyperbolic.dilationMatrix_smul_t]
    nlinarith [mem_Ioi.1 hP, le_max_left (n : ℝ) 1]
  · show S.proj ((g₀ i * _) • _) = S.proj ((g₀ i * _) • P)
    rw [mul_smul, mul_smul]
    congr 2
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · simp only [Hyperbolic.dilationMatrix_smul_z]
      push_cast
      ring
    · simp only [Hyperbolic.dilationMatrix_smul_t]
      ring

/-- **Compact cores bounded by tori.** The core at height two of charts of all the cusps is a
connected compact set, a deformation retract, whose frontier consists of the tori of height two,
which have disjoint collars. -/
theorem exists_torus_bounded_core (S : CompleteStructure X) {k : ℕ} (D : S.FillingData (Fin k))
    (hCc : IsCompact (D.core 2)) :
    ∃ (e : Fin k → Circle × Circle × ℝ → X) (r : C(X, D.core 2)),
      IsConnected (D.core 2) ∧ (∀ i, IsOpenEmbedding (e i)) ∧
      (∀ i p, e i p ∈ D.core 2 ↔ p.2.2 ≤ 0) ∧ Pairwise (Disjoint on fun i => range (e i)) ∧
      (∀ i, range (fun q : Circle × Circle => e i (q.1, q.2, 0)) =
        (D.chart i).E '' {q | (q.2.2 : ℝ) = 2}) ∧
      frontier (D.core 2) ⊆ ⋃ i, range (fun q : Circle × Circle => e i (q.1, q.2, 0)) ∧
      (∀ x : D.core 2, r x = x) ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(D.core 2, X)).comp r).Homotopic
        (ContinuousMap.id X) := by
  have := S.metrizableSpace
  have : PathConnectedSpace X := S.pathConnectedSpace_carrier
  let E : Fin k → Circle × Circle × Ici (1 : ℝ) → X := fun i => (D.chart i).E
  have hE : ∀ i, IsClosedEmbedding (E i) := fun i => (D.chart i).isClosedEmbedding
  have hEE : ∀ {i j q q'}, E i q = E j q' → i = j ∧ q = q' := fun {i j q q'} h =>
    D.eq_of_apply_eq h
  have hhigh : ∀ (i : Fin k) (t : ℝ), IsClosed (E i '' {q | t ≤ (q.2.2 : ℝ)}) := fun i t =>
    (hE i).isClosedMap _ (isClosed_le continuous_const (by fun_prop))
  obtain ⟨φ, hφ, hφ0, hφs, lo, hi, hlo, hφr⟩ := exists_height_slab le_rfl
  have hmemC : ∀ i q, E i q ∈ D.core 2 ↔ (q.2.2 : ℝ) ≤ 2 := fun i q => D.apply_mem_core_iff
  have hcover : ∀ x, x ∈ D.core 2 ∨ ∃ i, x ∈ range (E i) := fun x =>
    (D.mem_core_or_exists 2 x).imp id fun ⟨i, q, _, hq⟩ => ⟨i, q, hq⟩
  -- the homotopy pushing the rays down
  let push : I → Circle × Circle × Ici (1 : ℝ) → Circle × Circle × Ici (1 : ℝ) := fun s q =>
    (q.1, q.2.1, ⟨(q.2.2 : ℝ) - s * max ((q.2.2 : ℝ) - 2) 0, mem_Ici.2 (by
      rcases le_total ((q.2.2 : ℝ) - 2) 0 with h | h
      · rw [max_eq_right h, mul_zero, sub_zero]
        exact q.2.2.2
      · rw [max_eq_left h]
        nlinarith [s.2.1, s.2.2])⟩)
  have hpush : Continuous fun p : I × (Circle × Circle × Ici (1 : ℝ)) => push p.1 p.2 :=
    (continuous_snd.fst).prodMk ((continuous_snd.snd.fst).prodMk (Continuous.subtype_mk
      (by fun_prop) _))
  have hpushT : ∀ s q, (q.2.2 : ℝ) ≤ 2 → push s q = q := fun s q h => by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    show (q.2.2 : ℝ) - s * max ((q.2.2 : ℝ) - 2) 0 = q.2.2
    rw [max_eq_right (by linarith)]
    simp
  classical
  let F : I × X → X := fun p => if h : ∃ i, p.2 ∈ range (E i) then
    E h.choose (push p.1 h.choose_spec.choose) else p.2
  have hFE : ∀ s i q, F (s, E i q) = E i (push s q) := fun s i q => by
    have h : ∃ j, E i q ∈ range (E j) := ⟨i, mem_range_self q⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := hEE h.choose_spec.choose_spec
    rw [show h.choose_spec.choose = q from h2]
    congr 1
  have hFC : ∀ s x, x ∈ (D.core 2) → F (s, x) = x := fun s x hx => by
    by_cases h : ∃ i, x ∈ range (E i)
    · obtain ⟨i, q, rfl⟩ := h
      rw [hFE, hpushT s q ((hmemC i q).1 hx)]
    · show dite _ _ _ = _
      rw [dif_neg h]
  have hF : Continuous F := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set (I × X)) =
        (univ ×ˢ (D.core 2)) ∪ ⋃ i, range fun p : I × (Circle × Circle × Ici (1 : ℝ)) =>
          (p.1, E i p.2) := by
      symm
      rw [eq_univ_iff_forall]
      rintro ⟨s, x⟩
      rcases hcover x with h | ⟨i, q, rfl⟩
      · exact Or.inl ⟨trivial, h⟩
      · exact Or.inr (mem_iUnion.2 ⟨i, (s, q), rfl⟩)
    rw [huniv]
    have hemb : ∀ i, IsClosedEmbedding fun p : I × (Circle × Circle × Ici (1 : ℝ)) =>
        (p.1, E i p.2) := fun i => IsClosedEmbedding.id.prodMap (hE i)
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hCc.isClosed)
      (isClosed_iUnion_of_finite fun i => (hemb i).isClosed_range)
    · exact continuous_snd.continuousOn.congr fun p hp => hFC p.1 p.2 hp.2
    · refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hemb i).isClosed_range)
        fun i => continuousOn_range_of_comp (hemb i).isInducing ?_
      have : (F ∘ fun p : I × (Circle × Circle × Ici (1 : ℝ)) => (p.1, E i p.2)) =
          fun p => E i (push p.1 p.2) := funext fun p => hFE p.1 i p.2
      rw [this]
      exact (hE i).continuous.comp hpush
  have hF0 : ∀ x, F (0, x) = x := fun x => by
    rcases hcover x with h | ⟨i, q, rfl⟩
    · exact hFC 0 x h
    · rw [hFE]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
      show (q.2.2 : ℝ) - ((0 : I) : ℝ) * max ((q.2.2 : ℝ) - 2) 0 = q.2.2
      simp
  have hF1 : ∀ x, F (1, x) ∈ (D.core 2) := fun x => by
    rcases hcover x with h | ⟨i, q, rfl⟩
    · rwa [hFC 1 x h]
    · rw [hFE, hmemC]
      show (q.2.2 : ℝ) - ((1 : I) : ℝ) * max ((q.2.2 : ℝ) - 2) 0 ≤ 2
      have := le_max_left ((q.2.2 : ℝ) - 2) 0
      simp only [Set.Icc.coe_one, one_mul]
      linarith
  let r : C(X, (D.core 2)) := ⟨fun x => ⟨F (1, x), hF1 x⟩, by fun_prop⟩
  have hr : ∀ x : (D.core 2), r x = x := fun x => Subtype.ext (hFC 1 x x.2)
  -- the collars
  let e : Fin k → Circle × Circle × ℝ → X := fun i p => E i (p.1, p.2.1, φ p.2.2)
  refine ⟨e, r, ?_, fun i => ⟨?_, ?_⟩, fun i p => ?_, ?_, fun i => ?_, ?_, hr, ?_⟩
  · have hsurj : Surjective r := fun y => ⟨y, hr y⟩
    exact isConnected_iff_connectedSpace.2 (hsurj.connectedSpace r.continuous)
  · exact (hE i).isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap hφ))
  · have : range (e i) = E i '' {q | lo < (q.2.2 : ℝ)} \ E i '' {q | hi ≤ (q.2.2 : ℝ)} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        have hp : lo < (φ p.2.2 : ℝ) ∧ (φ p.2.2 : ℝ) < hi := by
          have := mem_range_self (f := φ) p.2.2
          rwa [hφr] at this
        refine ⟨⟨_, hp.1, rfl⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
        obtain ⟨-, rfl⟩ := hEE hqe
        exact not_lt.2 hq hp.2
      · rintro ⟨⟨q, hq, rfl⟩, hq'⟩
        have : q.2.2 ∈ range φ := by
          rw [hφr]
          exact ⟨hq, not_le.1 fun h => hq' ⟨q, h, rfl⟩⟩
        obtain ⟨s, hs⟩ := this
        exact ⟨(q.1, q.2.1, s), by simp only [e, hs]⟩
    rw [this]
    exact ((D.chart i).isOpen_image_setOf_lt hlo.le).sdiff (hhigh i hi)
  · show E i _ ∈ (D.core 2) ↔ _
    rw [hmemC]
    exact hφs p.2.2
  · exact fun i j hij => Disjoint.mono (range_comp_subset_range _ (E i))
      (range_comp_subset_range _ (E j)) (D.disjoint hij)
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, hφ0, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, q.2.1), congrArg (fun t => E i (q.1, q.2.1, t))
        (Subtype.ext (hφ0.trans (mem_ofPred.1 hq).symm) : φ 0 = q.2.2)⟩
  · intro x hx
    rw [hCc.isClosed.frontier_eq] at hx
    by_contra hne
    have hxh : x ∈ (⋃ i, E i '' {q | 2 ≤ (q.2.2 : ℝ)})ᶜ := fun h => by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine hne (mem_iUnion.2 ⟨i, (q.1, q.2.1), ?_⟩)
      have hqT : q.2.2 = φ 0 := Subtype.ext ((le_antisymm ((hmemC i q).1 hx.1) hq).trans hφ0.symm)
      show E i _ = _
      rw [← hqT]
    refine hx.2 (mem_interior.2 ⟨(⋃ i, E i '' {q | 2 ≤ (q.2.2 : ℝ)})ᶜ, fun y hy i hyi => ?_,
      (isClosed_iUnion_of_finite fun i => hhigh i 2).isOpen_compl, hxh⟩)
    obtain ⟨q, hq, rfl⟩ := hyi
    exact hy (mem_iUnion.2 ⟨i, q, le_of_lt (mem_ofPred.1 hq), rfl⟩)
  · exact ContinuousMap.Homotopic.symm ⟨{ toFun := F
                                          continuous_toFun := hF
                                          map_zero_left := hF0
                                          map_one_left := fun x => rfl }⟩

end Manifold3.CompressibleTorus

/-
The flow of interactions over a compact set sees the interactions over a larger one.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# The flow of interactions is local

Two functionals are equal over a set of points when they have equal values on the test kernels each
point of whose support has a coordinate in that set.  For a kernel with proper support the flow of
interactions is local in this sense: for every compact set `K` and every coefficient there is a
compact set `L` such that two flows from interactions that are equal over `L` are equal over `K` at
this coefficient at every time.

## Main definitions and results

* `BVTheory.EqOver`: functionals that are equal over a set.
* `BVTheory.IsInteractionLine`: the solutions of the differential equation of the flow.
* `BVTheory.exists_eqOver_flowField`: the right hand side of the equation is local.
* `BVTheory.exists_eqOver_interactionLine`, `BVTheory.exists_isCompact_forall_isRGFlow`: the flow
  is local.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P : Kernel E 2} {K K' L : Set M}

/-- Two functionals are **equal over** a set when they have equal values on the test kernels each
point of whose support has a coordinate in the set. -/
def EqOver (K : Set M) (F G : Functional E k) : Prop :=
  ∀ s : Kernel E k, IsTestKernel s → (∀ x ∈ tsupport s, ∃ p, x p ∈ K) → F s = G s

theorem EqOver.mono {F G : Functional E k} (h : EqOver K' F G) (hK : K ⊆ K') :
    EqOver K F G :=
  fun s hs hsK => h s hs fun x hx => (hsK x hx).imp fun _ hp => hK hp

theorem EqOver.symm {F G : Functional E k} (h : EqOver K F G) : EqOver K G F :=
  fun s hs hsK => (h s hs hsK).symm

theorem EqOver.trans {F G H : Functional E k} (h : EqOver K F G) (h' : EqOver K G H) :
    EqOver K F H :=
  fun s hs hsK => (h s hs hsK).trans (h' s hs hsK)

/-- A **line of the flow** of interactions with propagator `P`: a path of interactions with
derivative `ħ ∂_P γ + ½ {γ, γ}_P`. -/
structure IsInteractionLine (P : Kernel E 2) (γ : ℝ → Series E) : Prop where
  /-- Its points are interactions. -/
  isInteraction : ∀ t, IsInteraction (γ t)
  /-- It solves the differential equation of the flow. -/
  hasDerivAt : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
    HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
      (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t

/-- The flow takes an interaction to the end of the line that starts there. -/
theorem isRGFlow_iff_isInteractionLine {A B : Series E} :
    IsRGFlow P A B ↔ ∃ γ, IsInteractionLine P γ ∧ γ 0 = A ∧ γ 1 = B :=
  ⟨fun ⟨γ, h0, h1, hγ, hd⟩ => ⟨γ, ⟨hγ, hd⟩, h0, h1⟩,
    fun ⟨γ, hγ, h0, h1⟩ => ⟨γ, h0, h1, hγ.isInteraction, hγ.hasDerivAt⟩⟩

/-- The supports on all lines of the flow from interactions with supports among those of a given one
are confined over a compact set to a compact set. -/
theorem exists_isConfinedOver_interactionLine [T2Space M] (hP : IsContractionKernel P)
    {A : Series E} (hA : ∀ i k, HasProperSupport (A i k)) (a : ℕ × ℕ) (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ γ : ℝ → Series E, IsInteractionLine P γ →
      (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
        ∀ t, IsConfinedOver (distSupport (γ t a.1 a.2)) K L :=
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have ⟨L, hL, h⟩ := exists_confined_flow hP.isProper a (fun b _ => hA b.1 b.2) hK
  ⟨L, hL, fun γ hγ h0 => h P subset_rfl γ h0 (fun t => (hγ.isInteraction t).isDistribution)
    (fun t => (hγ.isInteraction t).eq_zero_or_weight) hγ.hasDerivAt⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The difference of two functionals on test kernels is a functional; it has no support over the
inner points of a set over which they are equal. -/
theorem exists_isDistribution_sub {F G : Functional E k}
    (hF : IsDistribution F ∧ HasProperSupport F) (hG : IsDistribution G ∧ HasProperSupport G) :
    ∃ D : Functional E k, (IsDistribution D ∧ HasProperSupport D) ∧
      (∀ s, IsTestKernel s → D s = F s - G s) ∧
      ∀ K, EqOver K F G → ∀ x ∈ distSupport D, ∀ p, x p ∉ interior K := by
  have h : IsTestFunctional (F - G) := by
    have h₁ := hF.1.isTestFunctional
    have h₂ := hG.1.isTestFunctional
    refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun m σ hσ hloc =>
      (h₁.contDiff_family m σ hσ hloc).sub (h₂.contDiff_family m σ hσ hloc)⟩
    · simp only [Pi.sub_apply, h₁.map_add s t hs ht, h₂.map_add s t hs ht]
      ring
    · simp only [Pi.sub_apply, h₁.map_smul c s hs, h₂.map_smul c s hs]
      ring
    · simp only [Pi.sub_apply, h₁.apply_projectKernel s hs, h₂.apply_projectKernel s hs]
  have hD : ∀ s, IsTestKernel s → extendTest (F - G) s = F s - G s :=
    fun s hs => h.extendTest_apply_testKernel hs
  have hsub : distSupport (extendTest (F - G)) ⊆ distSupport F ∪ distSupport G :=
    distSupport_subset_of_eq_zero ((isClosed_distSupport F).union (isClosed_distSupport G))
      fun t ht hd => by
        rw [disjoint_union_right] at hd
        rw [hD t ht, hF.1.apply_eq_zero_of_disjoint hd.1, hG.1.apply_eq_zero_of_disjoint hd.2,
          sub_zero]
  refine ⟨extendTest (F - G), ⟨h.extendTest_spec.1, fun j C hC => ?_⟩, hD,
    fun K hK x hx p hp => notMem_distSupport (isOpen_interior.preimage (continuous_apply p)) hp
      (fun t ht hts => ?_) hx⟩
  · exact ((hF.2 j C hC).union (hG.2 j C hC)).of_isClosed_subset
      ((isClosed_distSupport _).inter (hC.isClosed.preimage (continuous_apply j)))
      fun x hx => (hsub hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  · rw [hD t ht, hK t ht fun y hy => ⟨p, interior_subset (hts hy)⟩, sub_self]

/-- A contraction over a set sees a functional only over each neighbourhood of the set. -/
theorem EqOver.contract {F F' : Functional E (2 + m)} (h : EqOver K' F F')
    (hP : IsSmoothKernel P) (hm : 0 < m) (hF : IsDistribution F ∧ HasProperSupport F)
    (hF' : IsDistribution F' ∧ HasProperSupport F') (hK : K ⊆ interior K') :
    EqOver K (BVTheory.contract P F) (BVTheory.contract P F') := fun w hw hwK => by
  obtain ⟨D, hD, hDs, hDK⟩ := exists_isDistribution_sub hF hF'
  have h0 : BVTheory.contract P D w = 0 := contract_eq_zero hD.1 P fun x hx _ hxw =>
    let ⟨_, hp⟩ := hwK _ hxw
    hDK K' h x hx _ (hK hp)
  have e := hF'.1.apply_eq_sum (t := Finset.univ) (c := ![1, -1]) (G := ![F, D])
    (fun a _ => by fin_cases a; exacts [hF.1, hD.1]) (fun s hs => by simp [hDs s hs])
    (isAdmissible_insertKernel hF'.2 hP hw hm) fun a _ => by
      fin_cases a
      exacts [isAdmissible_insertKernel hF.2 hP hw hm, isAdmissible_insertKernel hD.2 hP hw hm]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  simp only [BVTheory.contract] at h0 ⊢
  rw [e]
  linarith

/-- **A cross contraction over a compact set** sees two functionals whose supports are confined over
it only over a larger compact set. -/
theorem exists_eqOver_crossContract (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ K', IsCompact K' ∧ K ⊆ interior K' ∧ ∀ {k l : ℕ}, 0 < k + l →
      ∀ {F F' : Functional E (1 + k)} {G G' : Functional E (1 + l)},
        IsDistribution F ∧ HasProperSupport F → IsDistribution F' ∧ HasProperSupport F' →
        IsDistribution G ∧ HasProperSupport G → IsDistribution G' ∧ HasProperSupport G' →
        IsConfinedOver (distSupport F) K L → IsConfinedOver (distSupport G) K L →
        EqOver K' F F' → EqOver K' G G' →
          EqOver K (crossContract P F G) (crossContract P F' G') := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset hL
  obtain ⟨L₂, hL₂, hPL⟩ := exists_isConfinedOver hPp hL₁
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset (hK.union hL₂)
  have hlink : ∀ {a b : M}, ![a, b] ∈ tsupport P ∨ ![b, a] ∈ tsupport P → a ∈ L₁ → b ∈ L₂ :=
    fun h ha => h.elim (fun h => hPL _ h 0 ha 1) fun h => hPL _ h 1 ha 0
  refine ⟨K', hK', subset_union_left.trans hKK', fun {k l} hkl {F F' G G'} hF hF' hG hG' hFL hGL
    hFF' hGG' w hw hwK => ?_⟩
  obtain ⟨D, hD, hDs, hDK⟩ := exists_isDistribution_sub hF hF'
  obtain ⟨D', hD', hDs', hDK'⟩ := exists_isDistribution_sub hG hG'
  replace hDK : ∀ x ∈ distSupport D, ∀ p, x p ∉ K ∪ L₂ := fun x hx p hp =>
    hDK K' hFF' x hx p (hKK' hp)
  replace hDK' : ∀ x ∈ distSupport D', ∀ p, x p ∉ K ∪ L₂ := fun x hx p hp =>
    hDK' K' hGG' x hx p (hKK' hp)
  have hopen : ∀ {j : ℕ} {C : Set M}, IsCompact C → IsOpen {x : Fin j → M | ∀ p, x p ∉ C} :=
    fun {j C} hC => by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun p =>
        (hC.isClosed.preimage (continuous_apply p)).isOpen_compl
  have h₁ : crossContract P F D' w = 0 := by
    refine crossContract_eq_zero hF.1 hD'.1 P (isOpen_setOf_confined hK.isClosed isOpen_interior)
      (fun x hx p hp j => hLL₁ (hFL x hx p hp j)) fun x hx y hy i j hij z hz hmem => ?_
    obtain ⟨p, hp⟩ := hwK z hz
    rcases hmem p with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hDK' y hy j (.inr (hlink hij (interior_subset (hx q (hq ▸ hp) i))))
    · exact hDK' y hy q (.inl (hq ▸ hp))
  have h₂ : crossContract P D G w = 0 := by
    refine crossContract_eq_zero hD.1 hG.1 P (hopen (hK.union hL₂)) hDK
      fun x hx y hy i j hij z hz hmem => ?_
    obtain ⟨p, hp⟩ := hwK z hz
    rcases hmem p with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hx q (.inl (hq ▸ hp))
    · exact hx i (.inr (hlink hij.symm (interior_subset (hLL₁ (hGL y hy q (hq ▸ hp) j)))))
  have h₃ : crossContract P D D' w = 0 := by
    refine crossContract_eq_zero hD.1 hD'.1 P (hopen (hK.union hL₂)) hDK
      fun x hx y hy i j _ z hz hmem => ?_
    obtain ⟨p, hp⟩ := hwK z hz
    rcases hmem p with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hx q (.inl (hq ▸ hp))
    · exact hDK' y hy q (.inl (hq ▸ hp))
  have e := crossContract_eq_sum hP hPp (t := Finset.univ)
    (u := Finset.univ) (c := ![1, -1]) (d := ![1, -1]) (F := F') (Fa := ![F, D]) (G := G')
    (Gb := ![G, D']) hF' (fun a _ => by fin_cases a; exacts [hF, hD]) hG'
    (fun a _ => by fin_cases a; exacts [hG, hD']) (fun s hs => by simp [hDs s hs])
    (fun s hs => by simp [hDs' s hs]) hw.1 (.inr ⟨hw, hkl⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, h₃] at e
  rw [e]
  ring

/-- **The right hand side of the equation of the flow is local**: over a compact set it sees an
interaction whose coefficients are confined over it only over a larger compact set. -/
theorem exists_eqOver_flowField (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ K', IsCompact K' ∧ ∀ {i m : ℕ}, 0 < m → ∀ {A A' : Series E}, IsInteraction A →
      IsInteraction A' →
      (∀ j l, seriesRank (j, l) < seriesRank (i, m) → IsConfinedOver (distSupport (A j l)) K L) →
      (∀ j l, seriesRank (j, l) < seriesRank (i, m) → EqOver K' (A j l) (A' j l)) →
        EqOver K (flowField P A i m) (flowField P A' i m) := by
  obtain ⟨K', hK', hKK', h⟩ := exists_eqOver_crossContract hP hPp hK hL
  refine ⟨K', hK', fun {i m} hm {A A'} hA hA' hAL hAA' w hw hwK => ?_⟩
  have hp : ∀ {A : Series E}, IsInteraction A → ∀ j l, IsDistribution (A j l) ∧
      HasProperSupport (A j l) := fun h j l => ⟨h.isDistribution j l, h.hasProperSupport j l⟩
  simp only [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · rcases i with _ | i
    · rfl
    · exact (hAA' i (2 + m) (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩))
        ).contract hP hm (hp hA _ _) (hp hA' _ _) hKK' w hw hwK
  · rw [seriesCross_apply, seriesCross_apply]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r _ => ?_
    have hr := Finset.mem_antidiagonal.mp r.2
    rw [Finset.mem_antidiagonal] at hq
    have hzero : ∀ {A : Series E}, IsInteraction A → ∀ {j l}, ¬3 ≤ 2 * j + l → A j l = 0 :=
      fun {A} hA {j l} hw => (hA.eq_zero_or_weight j l).resolve_right hw
    by_cases h₁ : 3 ≤ 2 * q.1 + (1 + r.1.1)
    swap
    · rw [hzero hA h₁, hzero hA' h₁, crossContract_zero_left, crossContract_zero_left]
    by_cases h₂ : 3 ≤ 2 * q.2 + (1 + r.1.2)
    swap
    · rw [hzero hA h₂, hzero hA' h₂, crossContract_zero_right P (hA.isDistribution _ _),
        crossContract_zero_right P (hA'.isDistribution _ _)]
    have hlt₁ : seriesRank (q.1, 1 + r.1.1) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    have hlt₂ : seriesRank (q.2, 1 + r.1.2) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    exact h (by omega) (hp hA _ _) (hp hA' _ _) (hp hA _ _) (hp hA' _ _) (hAL _ _ hlt₁)
      (hAL _ _ hlt₂) (hAA' _ _ hlt₁) (hAA' _ _ hlt₂) _ (hw.castKernel _) fun x hx =>
        have hx' := tsupport_castKernel_subset _ w hx
        have ⟨_, hp⟩ := hwK (x ∘ Fin.cast hr.symm) hx'
        ⟨_, hp⟩

/-- **The flow of interactions is local**: over a compact set a coefficient at any time sees the
interaction at time zero only over a larger compact set, the same for all interactions with supports
among those of a given one. -/
theorem exists_eqOver_interactionLine (hP : IsContractionKernel P) {A : Series E}
    (hA : ∀ i k, HasProperSupport (A i k)) (a : ℕ × ℕ) (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ γ γ' : ℝ → Series E, IsInteractionLine P γ → IsInteractionLine P γ' →
      (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
      (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → EqOver L (γ 0 b.1 b.2) (γ' 0 b.1 b.2)) →
        ∀ t, EqOver K (γ t a.1 a.2) (γ' t a.1 a.2) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r → ∀ {K : Set M}, IsCompact K →
      ∃ L, IsCompact L ∧ ∀ γ γ' : ℝ → Series E, IsInteractionLine P γ → IsInteractionLine P γ' →
        (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
        (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → EqOver L (γ 0 b.1 b.2) (γ' 0 b.1 b.2)) →
          ∀ t, EqOver K (γ t a.1 a.2) (γ' t a.1 a.2) from this _ a rfl hK
  clear! a K
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr K hK
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  have : Finite {b : ℕ × ℕ // b ∈ s ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s.finite_toSet.subset fun _ hb => hb.1)
  choose Lb hLb hconf using fun b : {b : ℕ × ℕ // b ∈ s ∧ seriesRank b < seriesRank a} =>
    exists_isConfinedOver_interactionLine hP hA b.1 hK
  obtain ⟨K', hK', hfield⟩ := exists_eqOver_flowField hP.isSmoothKernel hP.isProper hK
    (isCompact_iUnion hLb)
  choose Lb' hLb' hagree using fun b : {b : ℕ × ℕ // b ∈ s ∧ seriesRank b < seriesRank a} =>
    ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl hK'
  refine ⟨K ∪ ⋃ b, Lb' b, hK.union (isCompact_iUnion hLb'), fun γ γ' hγ hγ' hsupp h0 t w hw hwK =>
    ?_⟩
  obtain ⟨i, m⟩ := a
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(hγ.isInteraction t).apply_zero, (hγ'.isInteraction t).apply_zero]
  refine eq_of_hasDerivAt_eq (g := fun t => γ' t i m w) (hγ.hasDerivAt i m hm w hw) (fun t => ?_)
    ((h0 (i, m) le_rfl).mono subset_union_left w hw hwK) t
  have e := hfield hm (hγ.isInteraction t) (hγ'.isInteraction t) (fun j l hjl =>
    (hconf ⟨(j, l), hs _ (weight_le_of_seriesRank_lt hjl), hjl⟩ γ hγ hsupp t).mono
      (subset_iUnion Lb _)) (fun j l hjl =>
    hagree ⟨(j, l), hs _ (weight_le_of_seriesRank_lt hjl), hjl⟩ γ γ' hγ hγ' hsupp (fun b hb =>
      (h0 b (hb.trans (weight_le_of_seriesRank_lt hjl))).mono
        ((subset_iUnion Lb' _).trans subset_union_right)) t) w hw hwK
  simp only [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  exact e ▸ hγ'.hasDerivAt i m hm w hw t

/-- **The end of a flow sees its beginning only over a compact set**, for each test kernel. -/
theorem exists_isCompact_forall_isRGFlow (hP : IsContractionKernel P) {A B : Series E}
    (h : IsRGFlow P A B) (i : ℕ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) :
    ∃ K : Set M, IsCompact K ∧ ∀ A' B' : Series E, IsRGFlow P A' B' →
      (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ K} →
        A' j l v = A j l v) → B' i m w = B i m w := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨∅, isCompact_empty, fun A' B' h' _ => ?_⟩
    obtain ⟨γ', hγ', -, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h'
    rw [(hγ.isInteraction 1).apply_zero, (hγ'.isInteraction 1).apply_zero]
  obtain ⟨K, hK, hwK⟩ := exists_meets_compact hw.2 hm
  obtain ⟨L, hL, hloc⟩ :=
    exists_eqOver_interactionLine hP (hγ.isInteraction 0).hasProperSupport (i, m) hK
  refine ⟨L, hL, fun A' B' h' hA' => ?_⟩
  obtain ⟨γ', hγ', rfl, rfl⟩ := isRGFlow_iff_isInteractionLine.1 h'
  exact (hloc γ γ' hγ hγ' (fun _ => subset_rfl) (fun b _ v hv hvL => (hA' _ _ v hv hvL).symm) 1 w hw
    hwK).symm

end BVTheory

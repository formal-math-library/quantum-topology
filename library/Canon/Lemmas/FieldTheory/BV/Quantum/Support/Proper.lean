/-
Proper supports propagate along the flows.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Propagation

/-!
# Proper supports along the flows

A set of tuples is confined to `L` over `K` when a tuple with a point in `K` has all its points in
`L`; a proper support is confined over every compact set to a compact one.  Along the flows with a
kernels supported in one proper set the compact sets can be chosen for all such kernels, all times
and all solutions at once.

## Main results

* `BVTheory.exists_confined_flow`, `BVTheory.exists_confined_interaction`: interactions.
* `BVTheory.exists_confined_support`: observables.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {M : Type u} {k : ℕ}

/-- The tuples in `S` with a point in `K` have all their points in `L`. -/
def IsConfinedOver (S : Set (Fin k → M)) (K L : Set M) : Prop :=
  ∀ x ∈ S, ∀ p, x p ∈ K → ∀ j, x j ∈ L

theorem IsConfinedOver.mono {S : Set (Fin k → M)} {K L L' : Set M} (h : IsConfinedOver S K L)
    (hL : L ⊆ L') : IsConfinedOver S K L' :=
  fun x hx p hp j => hL (h x hx p hp j)

variable [TopologicalSpace M]

/-- A proper set of tuples is confined over a compact set to a compact one. -/
theorem exists_isConfinedOver {S : Set (Fin k → M)}
    (hS : ∀ (p : Fin k) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x p ∈ C}))
    {K : Set M} (hK : IsCompact K) : ∃ L, IsCompact L ∧ IsConfinedOver S K L :=
  ⟨⋃ (p) (j), (fun x : Fin k → M => x j) '' (S ∩ {x | x p ∈ K}),
    isCompact_iUnion fun p => isCompact_iUnion fun j => (hS p K hK).image (continuous_apply j),
    fun x hx p hp j => mem_iUnion₂.2 ⟨p, j, x, ⟨hx, hp⟩, rfl⟩⟩

/-- The tuples confined to an open set over a closed one form an open set. -/
theorem isOpen_setOf_confined {K L : Set M} (hK : IsClosed K) (hL : IsOpen L) :
    IsOpen {x : Fin k → M | ∀ p, x p ∈ K → ∀ j, x j ∈ L} := by
  rw [show {x : Fin k → M | ∀ p, x p ∈ K → ∀ j, x j ∈ L} =
      ⋂ p, ({x : Fin k → M | x p ∈ K}ᶜ ∪ ⋂ j, {x | x j ∈ L}) by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]]
  exact isOpen_iInter_of_finite fun p => (hK.preimage (continuous_apply p)).isOpen_compl.union
    (isOpen_iInter_of_finite fun j => hL.preimage (continuous_apply j))

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [LocallyCompactSpace M]
  {E : FieldBundle n M} {S : Set (Fin 2 → M)} {A : Series E}

/-- **Proper supports propagate along the flows**, uniformly in the time and in the kernels
supported in one proper set: sets that hold the supports of the coefficients of at most the weight
of `a` at time zero confine the coefficient `a` at every time.  Of the series on the path only
linearity, continuity and the absence of coefficients of small weight are used, nothing about their
supports. -/
theorem exists_confined_flow
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x j ∈ C})) (a : ℕ × ℕ)
    (hA : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → HasProperSupport (A b.1 b.2)) {K : Set M}
    (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ : ℝ → Series E,
      (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
      (∀ t i k, IsDistribution (γ t i k)) → (∀ t i k, γ t i k = 0 ∨ 3 ≤ 2 * i + k) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      ∀ t, IsConfinedOver (distSupport (γ t a.1 a.2)) K L := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r →
      (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → HasProperSupport (A b.1 b.2)) →
      ∀ {K : Set M}, IsCompact K →
      ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ : ℝ → Series E,
        (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
        (∀ t i k, IsDistribution (γ t i k)) → (∀ t i k, γ t i k = 0 ∨ 3 ≤ 2 * i + k) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        ∀ t, IsConfinedOver (distSupport (γ t a.1 a.2)) K L from this _ a rfl hA hK
  clear! a K
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr hA K hK
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  have : Finite {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s₀.finite_toSet.subset fun _ hb => hb.1)
  choose Lb hLb hb₁ using fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
    ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl
      (fun c hc => hA c (hc.trans (weight_le_of_seriesRank_lt b.2.2))) hK₁
  obtain ⟨L₁, hL₁, hL₀₁⟩ := exists_compact_superset (hK₁.union (isCompact_iUnion hLb))
  obtain ⟨L₂, hL₂, hPL⟩ := exists_isConfinedOver hP hL₁
  choose Lb' hLb' hb₂ using fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
    ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl
      (fun c hc => hA c (hc.trans (weight_le_of_seriesRank_lt b.2.2))) hL₂
  obtain ⟨L₃, hL₃, hL₂₃⟩ := exists_compact_superset (hL₁.union (isCompact_iUnion hLb'))
  obtain ⟨La, hLa, hconf⟩ := exists_isConfinedOver
    (S := distSupport (A a.1 a.2)) (hA a le_rfl) hK₁
  refine ⟨L₃ ∪ La, hL₃.union hLa, fun P hPS γ hγ0 hγ hw3 hd t => ?_⟩
  obtain ⟨i, m⟩ := a
  have hlow₁ : ∀ b : ℕ × ℕ, seriesRank b < seriesRank (i, m) → ∀ t,
      IsConfinedOver (distSupport (γ t b.1 b.2)) K₁ (interior L₁) := fun b hb t =>
    (hb₁ ⟨b, hs₀ b (weight_le_of_seriesRank_lt hb), hb⟩ P hPS γ hγ0 hγ hw3 hd t).mono
      ((subset_iUnion Lb _).trans (subset_union_right.trans hL₀₁))
  have hlow₂ : ∀ b : ℕ × ℕ, seriesRank b < seriesRank (i, m) → ∀ t,
      IsConfinedOver (distSupport (γ t b.1 b.2)) L₂ (interior L₃) := fun b hb t =>
    (hb₂ ⟨b, hs₀ b (weight_le_of_seriesRank_lt hb), hb⟩ P hPS γ hγ0 hγ hw3 hd t).mono
      ((subset_iUnion Lb' _).trans (subset_union_right.trans hL₂₃))
  have hL₁₃ : interior L₁ ⊆ L₃ ∪ La := fun x hx =>
    Or.inl (interior_subset (hL₂₃ (Or.inl (interior_subset hx))))
  intro x hx p hp j
  by_contra hj
  refine notMem_distSupport (W := (fun z : Fin m → M => z p) ⁻¹' interior K₁ ∩
      (fun z : Fin m → M => z j) ⁻¹' (L₃ ∪ La)ᶜ)
    ((isOpen_interior.preimage (continuous_apply p)).inter
      ((hL₃.union hLa).isClosed.isOpen_compl.preimage (continuous_apply j)))
    ⟨hKK₁ hp, hj⟩ (fun w hw hsupp => ?_) hx
  have hm : 0 < m := Fin.pos p
  have h0 : γ 0 i m w = 0 := by
    refine (hγ 0 i m).apply_eq_zero_of_disjoint
      (disjoint_left.2 fun z hz hzF => (hsupp hz).2 (Or.inr ?_))
    exact hconf z (hγ0 (i, m) hzF) p (interior_subset (hsupp hz).1) j
  rw [← h0]
  refine eq_apply_zero_of_hasDerivAt_zero (f := fun t => γ t i m w) (fun t => ?_) t
  convert hd i m hm w hw t using 1
  have hc : hbarShift (fun _ => contract P) (γ t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · have hlt : seriesRank (i, 2 + m) < seriesRank (i + 1, m) :=
        seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩)
      exact contract_eq_zero (hγ t i (2 + m)) P fun x hx _ hxw => (hsupp hxw).2
        (hL₁₃ (hlow₁ (i, 2 + m) hlt t x hx _ (interior_subset (hsupp hxw).1) _))
  have hx' : seriesCross P (γ t) (γ t) i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases hw3 t i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    rcases hw3 t i₂ (1 + l) with h2 | h2
    · rw [h2, crossContract_zero_right P (hγ t _ _), Pi.zero_apply]
    have hlt₁ : seriesRank (i₁, 1 + k) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero (hγ t _ _) (hγ t _ _) P
      ((isOpen_setOf_confined hK₁.isClosed isOpen_interior).inter
        (isOpen_setOf_confined hL₂.isClosed isOpen_interior))
      (fun x hx => ⟨hlow₁ (i₁, 1 + k) hlt₁ t x hx, hlow₂ (i₁, 1 + k) hlt₁ t x hx⟩)
      fun x hx y hy q q' hqq z hz' hmem => ?_
    have hz : z ∈ tsupport w := tsupport_castKernel_subset _ _ hz'
    refine (hsupp hz).2 (?_ : z j ∈ L₃ ∪ La)
    have hy₁ := hlow₁ (i₂, 1 + l) hlt₂ t y hy
    have hy₂ := hlow₂ (i₂, 1 + l) hlt₂ t y hy
    have hzp : z p ∈ K₁ := interior_subset (hsupp hz).1
    rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
    · have hxall : ∀ r, x r ∈ interior L₁ := hx.1 q₀ (hq₀ ▸ hzp)
      rcases hmem j with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact hr ▸ hL₁₃ (hxall r)
      · have hy' : y q' ∈ L₂ := hqq.elim (fun h => hPL _ (hPS h) 0 (interior_subset (hxall q)) 1)
          fun h => hPL _ (hPS h) 1 (interior_subset (hxall q)) 0
        exact hr ▸ Or.inl (interior_subset (hy₂ q' hy' r))
    · have hyall : ∀ r, y r ∈ interior L₁ := hy₁ q₀ (hq₀ ▸ hzp)
      rcases hmem j with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hx' : x q ∈ L₂ := hqq.elim (fun h => hPL _ (hPS h) 1 (interior_subset (hyall q')) 0)
          fun h => hPL _ (hPS h) 0 (interior_subset (hyall q')) 1
        exact hr ▸ Or.inl (interior_subset (hx.2 q hx' r))
      · exact hr ▸ hL₁₃ (hyall r)
  rw [hc, hx', mul_zero, add_zero]

/-- **Interactions stay properly supported along the flows**, uniformly in the time and in the
kernels supported in one proper set. -/
theorem exists_confined_interaction
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x j ∈ C}))
    (hA : ∀ i k, HasProperSupport (A i k)) (a : ℕ × ℕ) {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ : ℝ → Series E, γ 0 = A →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      ∀ t, IsConfinedOver (distSupport (γ t a.1 a.2)) K L :=
  have ⟨L, hL, h⟩ := exists_confined_flow hP a (fun b _ => hA b.1 b.2) hK
  ⟨L, hL, fun P hPS γ h0 hγ hd => h P hPS γ (fun _ => h0 ▸ subset_rfl)
    (fun t => (hγ t).isDistribution) (fun t => (hγ t).eq_zero_or_weight) hd⟩

/-- **Observables keep compact supports along the linearised flow**, uniformly in the time and in
the solutions with common supports at time zero. -/
theorem exists_confined_support
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x j ∈ C}))
    (hA : ∀ i k, HasProperSupport (A i k)) (a : ℕ × ℕ) {C : Set M} (hC : IsCompact C) :
    ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ η : ℝ → Series E, γ 0 = A →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      (∀ t i k, IsDistribution (η t i k)) →
      (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => η t i m w)
          (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
      (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
        distSupport (η 0 b.1 b.2) ⊆ univ.pi fun _ => C) →
      ∀ t, distSupport (η t a.1 a.2) ⊆ univ.pi fun _ => L := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r →
      ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ η : ℝ → Series E, γ 0 = A →
        (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        (∀ t i k, IsDistribution (η t i k)) →
        (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => η t i m w)
            (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
        (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
          distSupport (η 0 b.1 b.2) ⊆ univ.pi fun _ => C) →
        ∀ t, distSupport (η t a.1 a.2) ⊆ univ.pi fun _ => L from this _ a rfl
  clear a
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  have : Finite {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s₀.finite_toSet.subset fun _ hb => hb.1)
  choose Lb hLb hb₁ using fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
    ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl
  obtain ⟨L₁, hL₁, hPL⟩ := exists_isConfinedOver hP (hC.union (isCompact_iUnion hLb))
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (2 * a.1 + a.2 + 1)
  choose Lg hLg hclu using fun b : {b : ℕ × ℕ // b ∈ s₁} =>
    exists_confined_interaction hP hA b.1 hL₁
  obtain ⟨L₂, hL₂, hL₁₂⟩ :=
    exists_compact_superset ((hC.union (isCompact_iUnion hLb)).union (isCompact_iUnion hLg))
  refine ⟨L₂, hL₂, fun P hPS γ η hγ0 hγ hdγ hη hdη hη₀ t => ?_⟩
  have hlow : ∀ b : ℕ × ℕ, seriesRank b < seriesRank a → ∀ t,
      distSupport (η t b.1 b.2) ⊆ univ.pi fun _ => C ∪ ⋃ b, Lb b := fun b hb t =>
    have hw := weight_le_of_seriesRank_lt hb
    (hb₁ ⟨b, hs₀ b hw, hb⟩ P hPS γ η hγ0 hγ hdγ hη hdη
      (fun b' hb' => hη₀ b' (hb'.trans hw)) t).trans
      (pi_mono fun _ _ => (subset_iUnion Lb _).trans subset_union_right)
  have hsub : C ∪ (⋃ b, Lb b) ⊆ L₂ :=
    subset_union_left.trans (hL₁₂.trans interior_subset)
  obtain ⟨i, m⟩ := a
  intro z hz p _
  by_contra hzp
  refine notMem_distSupport (W := (fun z : Fin m → M => z p) ⁻¹' L₂ᶜ)
    (hL₂.isClosed.isOpen_compl.preimage (continuous_apply p)) hzp (fun w hw hsupp => ?_) hz
  have h0 : η 0 i m w = 0 := (hη 0 i m).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun z' hz' hzF => hsupp hz' (hsub (Or.inl (hη₀ (i, m) le_rfl hzF p trivial))))
  rw [← h0]
  refine eq_apply_zero_of_hasDerivAt_zero (f := fun t => η t i m w) (fun t => ?_) t
  convert hdη i m w hw t using 1
  have hc : hbarShift (fun _ => contract P) (η t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · have hlt : seriesRank (i, 2 + m) < seriesRank (i + 1, m) :=
        seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩)
      exact contract_eq_zero (hη t i (2 + m)) P fun x hx _ hxw =>
        hsupp hxw (hsub (hlow (i, 2 + m) hlt t hx _ trivial))
  have hx' : seriesCross P (γ t) (η t) i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases (hγ t).eq_zero_or_weight i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero ((hγ t).isDistribution _ _) (hη t _ _) P
      (isOpen_setOf_confined hL₁.isClosed (isOpen_interior (s := L₂)))
      (fun x hx => (hclu ⟨(i₁, 1 + k), hs₁ _ (by simp only; omega)⟩ P hPS γ hγ0 hγ hdγ t).mono
        (((subset_iUnion Lg _).trans subset_union_right).trans hL₁₂) x hx)
      fun x hx y hy q q' hqq z hz' hmem => ?_
    refine hsupp (tsupport_castKernel_subset _ _ hz') (?_ : z p ∈ L₂)
    have hy' : ∀ q, y q ∈ C ∪ ⋃ b, Lb b := fun q => hlow (i₂, 1 + l) hlt₂ t hy q trivial
    have hxq : x q ∈ L₁ := hqq.elim (fun h => hPL _ (hPS h) 1 (hy' q') 0)
      fun h => hPL _ (hPS h) 0 (hy' q') 1
    rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
    · rw [← hq₀]
      exact interior_subset (hx q hxq q₀)
    · rw [← hq₀]
      exact hsub (hy' q₀)
  rw [hc, hx', add_zero]

end BVTheory

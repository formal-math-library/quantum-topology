/-
The linearised flow of observables sees an interaction only over a compact set.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Cutoff

/-!
# The linearised flow is local

The supports of observables stay in one compact set along the linearised flow up to any weight, so
the cross terms with an interaction see it only over the points that the propagator links to this
set.  By the locality of the flow of interactions the end point of the linearised flow is the same
for all interactions that agree over a large enough compact set.

## Main results

* `BVTheory.EqOver.seriesCross`: the cross terms of two interactions with an observable.
* `BVTheory.exists_isCompact_forall_isObservableFlow`: the linearised flow is local.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {L : Set M}

/-- Cross terms with an observable supported in the powers of `L` see the other factor only over
the points that the kernel links to `L`. -/
theorem EqOver.crossContract {k l : ℕ} {F F' : Functional E (1 + k)}
    (h : EqOver (Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' L)) F F')
    (hP : IsContractionKernel P) {G : Functional E (1 + l)} (hG : IsDistribution G)
    (hL : IsCompact L) (hGL : distSupport G ⊆ univ.pi fun _ => L) {w : Kernel E (k + l)}
    (hw : IsTestKernel w) : BVTheory.crossContract P F G w = BVTheory.crossContract P F' G w := by
  have hGc : IsCompact (distSupport G) :=
    (isCompact_univ_pi fun _ => hL).of_isClosed_subset (isClosed_distSupport G) hGL
  rw [crossContract_apply, crossContract_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  rw [tensor_apply, tensor_apply]
  refine h _ (isTestKernel_apply_crossArray hP.isSmoothKernel hP.isProper hG hGc hπ hw)
    fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := IsTensorAdmissible.tsupport_apply_subset (isTensorAdmissible_crossArray
    (F := (0 : Functional E (1 + k))) (G := G) hP.isSmoothKernel hP.isProper
    (hasProperSupport_of_isCompact (by rw [distSupport_zero]; exact isCompact_empty))
    (hasProperSupport_of_isCompact hGc) hπ hw.1 (.inr (.inl hGc))) hG hx
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  exact ⟨a, (x a, y b), ⟨hab x y (tsupport_crossArray_subset P π w hxy).1, hGL hy b trivial⟩, rfl⟩

/-- Two interactions have the same cross terms with observables supported in the powers of `L` when
they are equal over the points that the kernel links to `L`. -/
theorem EqOver.seriesCross {A A' O : Series E} {i m : ℕ}
    (h : ∀ j l, 2 * j + l ≤ 2 * i + m + 1 →
      EqOver (Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' L)) (A j l) (A' j l))
    (hP : IsContractionKernel P) (hA : IsInteraction A) (hA' : IsInteraction A')
    (hL : IsCompact L) (hO : ∀ j l, 2 * j + l ≤ 2 * i + m →
      IsDistribution (O j l) ∧ distSupport (O j l) ⊆ univ.pi fun _ => L) {w : Kernel E m}
    (hw : IsTestKernel w) :
    BVTheory.seriesCross P A O i m w = BVTheory.seriesCross P A' O i m w := by
  simp only [BVTheory.seriesCross, jetCross, Finset.sum_apply, castFunctional]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_
  have hq' := Finset.mem_antidiagonal.mp hq
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
  by_cases h3 : 3 ≤ 2 * q.1 + (1 + a)
  · obtain ⟨hO₁, hO₂⟩ := hO q.2 (1 + b) (by omega)
    exact (h q.1 (1 + a) (by omega)).crossContract hP hO₁ hL hO₂ hw
  · simp only [(hA.eq_zero_or_weight q.1 (1 + a)).resolve_right h3,
      (hA'.eq_zero_or_weight q.1 (1 + a)).resolve_right h3]

/-- **The linearised flow is local**: each coefficient of its end point is the same for all
interactions that agree over a large enough compact set. -/
theorem exists_isCompact_forall_isObservableFlow (hP : IsContractionKernel P) {A O R : Series E}
    (h : IsObservableFlow P A O R) (i m : ℕ) :
    ∃ K : Set M, IsCompact K ∧ ∀ A' R' : Series E, IsObservableFlow P A' O R' →
      (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ K} →
        A' j l v = A j l v) → R' i m = R i m := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨γ, η, rfl, hγ, h0, rfl, hη, hdγ, hdη⟩ := h
  -- a compact set whose powers contain the supports of the observables at all times
  choose C _ hC hηC using fun b : ℕ × ℕ => (hη 0 b.1 b.2).2.2
  choose L₀ hL₀ hηL using fun b : ℕ × ℕ => exists_confined_support (S := tsupport P)
    hP.isProper (hγ 0).hasProperSupport b
    ((weightIndices (2 * i + m)).isCompact_biUnion fun b _ => hC b)
  set L := ⋃ b ∈ weightIndices (2 * i + m), L₀ b
  have hL : IsCompact L := (weightIndices (2 * i + m)).isCompact_biUnion fun b _ => hL₀ b
  have hηL' : ∀ t j l, 2 * j + l ≤ 2 * i + m → distSupport (η t j l) ⊆ univ.pi fun _ => L :=
    fun t j l h => (hηL (j, l) P subset_rfl γ η rfl hγ hdγ (fun t i k => (hη t i k).1) hdη
      (fun b hb => (hηC b).trans (pi_mono fun _ _ => subset_biUnion_of_mem (u := C)
        (mem_weightIndices (hb.trans h)))) t).trans
      (pi_mono fun _ _ => subset_biUnion_of_mem (u := L₀) (mem_weightIndices (b := (j, l)) h))
  -- the interactions agree over the points linked to it
  choose K hK hγK using fun b : ℕ × ℕ => exists_eqOver_interactionLine hP
    (hγ 0).hasProperSupport b ((isCompact_kernelRelation hP.isProper hL).2.image continuous_fst)
  refine ⟨⋃ b ∈ weightIndices (2 * i + m + 1), K b,
    (weightIndices (2 * i + m + 1)).isCompact_biUnion fun b _ => hK b, ?_⟩
  rintro _ _ ⟨γ', η', rfl, hγ', h0', rfl, hη', hdγ', hdη'⟩ hag
  have hag' : ∀ (t : ℝ) j l, 2 * j + l ≤ 2 * i + m + 1 →
      EqOver (Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' L)) (γ' t j l) (γ t j l) :=
    fun t j l h => (hγK (j, l) γ γ' ⟨hγ, hdγ⟩ ⟨hγ', hdγ'⟩ (fun _ => subset_rfl)
      (fun b _ v hv hs => (hag b.1 b.2 v hv fun x hx => (hs x hx).imp fun _ ha =>
        mem_biUnion (mem_weightIndices (b := (j, l)) h) ha).symm) t).symm
  suffices ∀ r j l, seriesRank (j, l) = r → 2 * j + l ≤ 2 * i + m → ∀ t, η' t j l = η t j l from
    this _ i m rfl le_rfl 1
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j l hr hjl t
    have hlow : ∀ t j' l', seriesRank (j', l') < seriesRank (j, l) → η' t j' l' = η t j' l' :=
      fun t j' l' h => ih _ (hr ▸ h) j' l' rfl ((weight_le_of_seriesRank_lt h).trans hjl) t
    refine (hη' t j l).1.ext_testKernel (hη t j l).1 (hη' t j l).2.2.isCompact_distSupport
      (hη t j l).2.2.isCompact_distSupport fun w hw =>
        eq_of_hasDerivAt_eq (f := fun t => η' t j l w) (g := fun t => η t j l w)
          (fun s => ?_) (hdη j l w hw) ((h0' j l w hw).trans (h0 j l w hw).symm) t
    have e := hdη' j l w hw s
    rwa [hbarShift_congr (hlow s), seriesCross_congr (hγ' s)
      (fun j' l' h => hlow s j' l' (seriesRank_lt_of_weight_lt h)),
      EqOver.seriesCross (fun j' l' h => hag' s j' l' (h.trans (Nat.succ_le_succ hjl))) hP (hγ' s)
        (hγ s) hL (fun j' l' h => ⟨(hη s j' l').1, hηL' s j' l' (h.trans hjl)⟩) hw] at e

end BVTheory

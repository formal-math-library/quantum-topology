/-
The 3D index as the sum over basic edges.
-/
import Canon.Lemmas.Checks.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.WellDefined

/-!
# The 3D index as a sum over basic edges

The index of an ideal triangulation with torus cusps is defined as a sum over the weights on basic
edges, in the form that depends on a quad choice.  It is also the sum over any representatives of
the edge weights modulo the cusp relations.  Both exist together and agree.
-/

noncomputable section

open Finset HahnSeries

namespace Checks.ThreeDIndex

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The index as a sum over any set that names the classes of edge weights. -/
theorem isIndexSum_iff_of_fibres (hT : T.IsTorusCusped) {A : Type*} (φ : (T.Edge → ℤ) → A)
    (hφ : Function.Surjective φ) (hk : ∀ k l, φ k = φ l ↔ -k + l ∈ T.cuspLattice)
    (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    T.IsIndexSum ω I ↔ ∃ s : SummableFamily ℤ ℤ A,
      (∀ k, s (φ k) = T.indexSummand ω k) ∧ s.hsum = I := by
  have hinv := hT.indexSummand_add_of_mem_cuspLattice ω
  let f : (T.Edge → ℤ) ⧸ T.cuspLattice → A := Quotient.lift φ fun k l hkl =>
    (hk k l).2 (QuotientAddGroup.leftRel_apply.1 hkl)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun a => ?_⟩
    · obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact QuotientAddGroup.eq.2 ((hk k l).1 hxy)
    · obtain ⟨k, rfl⟩ := hφ a
      exact ⟨QuotientAddGroup.mk k, rfl⟩
  let e := Equiv.ofBijective f hf
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := h.exists_family hinv
    refine ⟨SummableFamily.Equiv e s, fun k => ?_, SummableFamily.hsum_equiv _ _⟩
    rw [SummableFamily.Equiv_toFun, ← hs k]
    exact congrArg s (e.symm_apply_apply (QuotientAddGroup.mk k))
  · rintro ⟨s, hs, rfl⟩ r hr
    refine ⟨SummableFamily.Equiv e.symm s, fun x => ?_, SummableFamily.hsum_equiv _ _⟩
    rw [SummableFamily.Equiv_toFun, Equiv.symm_symm, ← hs (r x)]
    exact congrArg s (congrArg f (hr x).symm)

open Classical in
/-- **The index as it is defined on the page:** with a quad choice and basic edges, the summands of
the quad choice over all weights on the basic edges have the sum `I` exactly when `I` is the index
as a sum over classes. -/
theorem isIndexSum_iff_basicEdges (hT : T.IsTorusCusped) {Q : T.Tet → Fin 3} {B : Finset T.Edge}
    (hB : T.IsBasicEdges Q B) (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    T.IsIndexSum ω I ↔ ∃ s : SummableFamily ℤ ℤ ({e // e ∈ B} → ℤ),
      (∀ k, s k = T.quadSummand Q ω (T.extendWeights B k)) ∧ s.hsum = I := by
  refine ⟨fun h => h.exists_family_basic hT hB, fun ⟨s, hs, hI⟩ => ?_⟩
  obtain ⟨-, hinj, hex⟩ := (isBasicEdges_iff_omitted hT).1 hB
  -- the weights on the basic edges congruent to given ones
  choose l hl hkl using hex
  have hext (k : T.Edge → ℤ) : T.extendWeights B (fun e => k e.1 - l k e.1) = k - l k :=
    T.extendWeights_restrict B (k - l k) fun e he => by simp [hkl k e he]
  refine (isIndexSum_iff_of_fibres hT (fun k (e : {e // e ∈ B}) => k e.1 - l k e.1) (fun g => ?_)
    (fun k m => ?_) ω I).2 ⟨s, fun k => ?_, hI⟩
  · refine ⟨T.extendWeights B g, ?_⟩
    have h0 : l (T.extendWeights B g) = 0 := hinj _ (hl _) fun e he => by
      rw [← hkl _ e he]
      simp [extendWeights, he]
    funext e
    simp [h0, extendWeights, e.2]
  · rw [cuspLattice_eq_redundantWeights]
    constructor
    · intro h
      have h' : k - l k = m - l m := by rw [← hext, ← hext, h]
      have : -k + m = l m - l k := by rw [← sub_eq_zero] at h' ⊢; rw [← neg_eq_zero, ← h']; abel
      exact this ▸ T.redundantWeights.sub_mem (hl m) (hl k)
    · intro h
      have h' := hinj (-(k - l k) + (m - l m)) ?_ fun e he => by simp [hkl k e he, hkl m e he]
      · funext e
        have := congrFun (neg_add_eq_zero.1 h') e.1
        exact this
      · have : -(k - l k) + (m - l m) = (-k + m) + (l k - l m) := by abel
        rw [this]
        exact T.redundantWeights.add_mem h (T.redundantWeights.sub_mem (hl k) (hl m))
  · rw [hs, hext, quadSummand_eq_indexSummand, sub_eq_add_neg]
    refine hT.indexSummand_add_of_mem_cuspLattice ω k _ ?_
    rw [cuspLattice_eq_redundantWeights]
    exact T.redundantWeights.neg_mem (hl k)

end Checks.ThreeDIndex

end

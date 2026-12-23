import Canon.CobordismSingularities.Proofs.Excision.Product.ProductZone
import Canon.CobordismSingularities.Proofs.Excision.Product.SplitEquation

/-!
# Adapted neighbourhoods of zones

Near a family with a zone, for points whose feet are deep in the zone with one label, the first
component of the normal defect depends only on the first component and the parameter, and the
other only on the other component.  So there the defect is split, its pieces at two such points
with the same component agree, and on the family the blocks of its derivative are idempotent.

## Main definitions

* `CobordismSingularities.Product.IsAdaptedNhd`

## Main results

* `CobordismSingularities.Product.IsProductZone.exists_adaptedNhd`
* `CobordismSingularities.Product.IsAdaptedNhd.pieceJet_eq`, `eventually_loc`
* `CobordismSingularities.Product.IsAdaptedNhd.isIdempotentElem_block`
-/

open Set Filter HigherBord Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Product

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {F : Bool → Type}
  [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)] {Λ : Type*}
  {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a} {φ : E × V → ℝ} {lam : E × V → Λ}
  {β : E →L[ℝ] E →L[ℝ] ℝ} {τ : E →L[ℝ] T} {n : ℕ} {S B W W' : Set (E × V)} {g : E × V → E}

/-- An open set in which, for points with feet of one label where `φ` is less than `3/4`, the
components of the defect depend only on the component in the same piece, the first one also on the
parameter. -/
structure IsAdaptedNhd (g : E × V → E) (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a)
    (φ : E × V → ℝ) (lam : E × V → Λ) (W' : Set (E × V)) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen W'
  /-- The components agree. -/
  proj_eq : ∀ q ∈ W', ∀ q' ∈ W', φ (q.1 - g q, q.2) < 3 / 4 → φ (q'.1 - g q', q'.2) < 3 / 4 →
    lam (q.1 - g q, q.2) = lam (q'.1 - g q', q'.2) → ∀ a, π a q.1 = π a q'.1 →
      (a = true → q.2 = q'.2) → π a (g q) = π a (g q')

omit [NormedSpace ℝ V] in
/-- Adapted sets can be shrunk. -/
theorem IsAdaptedNhd.mono {W'' : Set (E × V)} (h : IsAdaptedNhd g i π φ lam W')
    (hW : IsOpen W'') (hsub : W'' ⊆ W') : IsAdaptedNhd g i π φ lam W'' :=
  ⟨hW, fun q hq q' hq' ↦ h.proj_eq q (hsub hq) q' (hsub hq')⟩

omit [NormedSpace ℝ V] in
/-- Near a point with its foot in the zone the feet are in it with the same label. -/
theorem IsProductZone.eventually_foot (hz : IsProductZone β τ S B i π φ lam)
    (h : IsNormalDefect β S g W) (hSB : S ⊆ B) {q : E × V} (hq : q ∈ W) {c : ℝ} (hc : c ≤ 1)
    (hφ : φ (q.1 - g q, q.2) < c) :
    ∀ᶠ q' in 𝓝 q, q' ∈ W ∧ φ (q'.1 - g q', q'.2) < c ∧
      lam (q'.1 - g q', q'.2) = lam (q.1 - g q, q.2) := by
  have hfS := h.foot_mem q hq
  have hfR : (q.1 - g q, q.2) ∈ {x ∈ B | φ x < 1} := ⟨hSB hfS, hφ.trans_le hc⟩
  have hB : B ∈ 𝓝 (q.1 - g q, q.2) :=
    mem_of_superset (hz.exchangeable.isOpen.mem_nhds hfR) fun x hx ↦ hx.1
  have hf : Tendsto (fun x : E × V ↦ (x.1 - g x, x.2)) (𝓝 q) (𝓝 (q.1 - g q, q.2)) :=
    (continuousAt_fst.sub (h.isSmoothAlongFibres.continuousOn.continuousAt
      (h.isOpen.mem_nhds hq))).prodMk continuousAt_snd
  filter_upwards [h.isOpen.mem_nhds hq,
    hf.eventually (((hz.continuousOn.continuousAt hB).eventually (Iio_mem_nhds hφ)).and
      (hz.exchangeable.eventually_eq _ ⟨hfS, hfR⟩))] with x hx hx'
  exact ⟨hx, hx'.1, hx'.2 (h.foot_mem x hx)⟩

/-- A zone has an adapted neighbourhood of the family. -/
theorem IsProductZone.exists_adaptedNhd [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hz : IsProductZone β τ S B i π φ lam) (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W) (hB : IsOpen B)
    (hSB : S ⊆ B) :
    ∃ W', IsAdaptedNhd g i π φ lam W' ∧ S ⊆ W' ∧ W' ⊆ W := by
  obtain ⟨βa, hβa⟩ := hz.form
  obtain ⟨W', hW', hSW', hW'W, -, hW'eq⟩ := hz.exchangeable.exists_adapted hβ hS h hz.isSplitting
    hβa (C := {x ∈ B | φ x < 3 / 4}) fun x hx ↦ by
      have hc := (hz.continuousOn.continuousAt (hB.mem_nhds (hSB hx.1))).continuousWithinAt
        (s := {x ∈ B | φ x < 3 / 4})
      have hle := hc.mem_closure hx.2 (t := Iic (3 / 4 : ℝ)) fun y hy ↦ le_of_lt hy.2
      rw [closure_Iic] at hle
      exact ⟨hSB hx.1, lt_of_le_of_lt hle (by norm_num)⟩
  refine ⟨W', ⟨hW', fun q hq q' hq' hφ hφ' hl a ha hs ↦ ?_⟩, hSW', hW'W⟩
  have := hW'eq q hq q' hq' ⟨hSB (h.foot_mem q (hW'W hq)), hφ⟩
    ⟨hSB (h.foot_mem q' (hW'W hq')), hφ'⟩ hl
  cases a
  · exact this.2 ha
  · exact this.1 ha (hs rfl)

variable (hz : IsProductZone β τ S B i π φ lam) (h : IsNormalDefect β S g W) (hSB : S ⊆ B)
  (hA : IsAdaptedNhd g i π φ lam W') (hW'W : W' ⊆ W)
include hz h hSB hA hW'W

omit [NormedSpace ℝ V] in
/-- The pieces of the defect at two points agree as far as the components do. -/
theorem IsAdaptedNhd.pieceJet_eq {q q' : E × V} (hq : q ∈ W') (hq' : q' ∈ W')
    (hφ : φ (q.1 - g q, q.2) < 3 / 4) (hφ' : φ (q'.1 - g q', q'.2) < 3 / 4)
    (hl : lam (q.1 - g q, q.2) = lam (q'.1 - g q', q'.2)) (a : Bool) (ha : π a q.1 = π a q'.1)
    (hs : a = true → q.2 = q'.2) :
    fibreJet (slicePiece i π g q a) (π a q.1, q.2) =
      fibreJet (slicePiece i π g q' a) (π a q'.1, q'.2) := by
  rw [← ha]
  refine fibreJet_congr_slice ?_
  have hc : ∀ x : E × V, π a x.1 = π a q.1 →
      Tendsto (fun y : F a ↦ (x.1 + i a (y - π a x.1), x.2)) (𝓝 (π a q.1)) (𝓝 x) := fun x hx ↦ by
    have hc : Continuous fun y : F a ↦ (x.1 + i a (y - π a x.1), x.2) := by fun_prop
    simpa [hx] using hc.tendsto (π a q.1)
  filter_upwards [(hc q rfl).eventually ((hA.isOpen.eventually_mem hq).and
      (hz.eventually_foot h hSB (hW'W hq) (by norm_num) hφ)),
    (hc q' ha.symm).eventually ((hA.isOpen.eventually_mem hq').and
      (hz.eventually_foot h hSB (hW'W hq') (by norm_num) hφ'))] with y hy hy'
  refine hA.proj_eq _ hy.1 _ hy'.1 hy.2.2.1 hy'.2.2.1
    (hy.2.2.2.trans (hl.trans hy'.2.2.2.symm)) a ?_ hs
  simp [hz.isSplitting.proj_incl, ha]

omit [NormedSpace ℝ V] in
/-- Near a point with its foot deep in the zone the defect is split. -/
theorem IsAdaptedNhd.eventually_loc {q : E × V} (hq : q ∈ W')
    (hφ : φ (q.1 - g q, q.2) < 3 / 4) (a : Bool) :
    ∀ᶠ e in 𝓝 q.1, π a (g (e, q.2)) = π a (g (q.1 + i a (π a (e - q.1)), q.2)) := by
  have hev := (hA.isOpen.eventually_mem hq).and
    (hz.eventually_foot h hSB (hW'W hq) (by norm_num) hφ)
  have h₁ : Continuous fun e : E ↦ (e, q.2) := by fun_prop
  have h₂ : Continuous fun e : E ↦ (q.1 + i a (π a (e - q.1)), q.2) := by fun_prop
  filter_upwards [(h₁.tendsto' q.1 q rfl).eventually hev,
    (h₂.tendsto' q.1 q (by simp)).eventually hev] with e he he'
  refine hA.proj_eq _ he.1 _ he'.1 he.2.2.1 he'.2.2.1 (he.2.2.2.trans he'.2.2.2.symm) a ?_
    fun _ ↦ rfl
  simp [map_sub, hz.isSplitting.proj_incl]

omit [NormedSpace ℝ V] in
/-- On the family the blocks of the derivative of the defect are idempotent. -/
theorem IsAdaptedNhd.isIdempotentElem_block {q : E × V} (hq : q ∈ W')
    (hφ : φ (q.1 - g q, q.2) < 3 / 4) (hid : IsIdempotentElem (fibreDeriv g q)) (a : Bool) :
    IsIdempotentElem ((π a).comp ((fibreDeriv g q).comp (i a))) := by
  have hs := hz.isSplitting
  have hg := h.isSmoothAlongFibres
  have hqW := hW'W hq
  have hD : fibreDeriv g q = blockMap i π fun b ↦ (π b).comp ((fibreDeriv g q).comp (i b)) := by
    conv_lhs =>
      rw [show fibreDeriv g q = fibreDeriv (productMap i π (slicePiece i π g q)) q from
        congrArg (fun J ↦ J.2.1)
          (hs.fibreJet_of_slices (hA.eventually_loc hz h hSB hW'W hq hφ))]
    rw [IsSplitting.fibreDeriv_productMap
      (fun b ↦ (isSmoothAlongFibres_slicePiece h.isOpen hg b).2) fun b ↦ by simpa using hqW]
    simp only [fibreDeriv_slicePiece hg hqW]
  ext y
  show π a (fibreDeriv g q (i a (π a (fibreDeriv g q (i a y))))) = π a (fibreDeriv g q (i a y))
  have hy : fibreDeriv g q (i a y) = i a (π a (fibreDeriv g q (i a y))) := by
    conv_lhs => rw [hD, hs.blockMap_incl]
    rfl
  rw [← hy]
  exact congrArg (π a) (DFunLike.congr_fun hid.eq (i a y))

end CobordismSingularities.Product

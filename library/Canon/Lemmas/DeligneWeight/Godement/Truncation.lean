/-
The derived global sections of a truncated complex.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic

/-!
# The derived global sections of a truncated complex

The complex `RΓ(X, τ≤m K)` is the part of `RΓ(X, K)` that has no cochains in the terms above `m` and
only those in the term `m` that the differential of `K` kills, because Godement's resolutions are
exact in the presheaf.

## Main results

* `ComparisonTheorems.DeligneWeight.DerivedSections.mem_range_map_truncationInclusion_iff`
-/

open CategoryTheory Opposite TopCat.Presheaf TopologicalSpace

namespace ComparisonTheorems.DeligneWeight.DerivedSections

variable {X : TopCat.{0}} {K : CochainComplex (RationalPresheaf X) ℕ} {m : ℤ}

/-- The truncation is the kernel of a map that kills it if each section that the map kills belongs to
it. -/
theorem isStalkExact_truncatedTermInclusion {q : ℕ} {F : RationalPresheaf X} {ψ : K.X q ⟶ F}
    (w : truncatedTermInclusion K m q ≫ ψ = 0)
    (h : ∀ U s, ψ.app U s = 0 → s ∈ truncatedSections K m q U) :
    IsStalkExact (truncatedTermInclusion K m q) ψ :=
  isStalkExact_of_exists w fun U s hs _ hx => ⟨U, le_rfl, hx, ⟨s, h _ s hs⟩,
    (ConcreteCategory.congr_hom ((K.X q).map_id (op U)) s).symm⟩

/-- The cochains of a term of `RΓ(X, τ≤m K)` in those of `RΓ(X, K)`. -/
theorem exists_godementMap_truncatedTermInclusion_eq_iff {b q : ℕ}
    {t : (godement (K.X q) (b + 1)).obj (op ⊤)} :
    (∃ s, (godementMap (truncatedTermInclusion K m q) (b + 1)).app (op ⊤) s = t) ↔
      (m < q → t = 0) ∧ (m = q → coefficientCoboundary (fun q => K.d q (q + 1)) b q t = 0) := by
  obtain h | h | h := lt_trichotomy m q
  · have h0 : truncatedTermInclusion K m q = 0 := NatTrans.ext (funext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun s => s.2.1 h))
    refine ⟨?_, fun ht => ⟨0, (map_zero _).trans (ht.1 h).symm⟩⟩
    rintro ⟨s, rfl⟩
    refine ⟨fun _ => ?_, fun h' => (h.ne h').elim⟩
    rw [h0, godementMap_zero]
    rfl
  · have h0 : truncatedTermInclusion K m q ≫ K.d q (q + 1) = 0 := NatTrans.ext (funext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun s => s.2.2 h))
    refine ⟨?_, fun ht => ((isStalkExact_truncatedTermInclusion h0 fun U s hs =>
      ⟨fun h' => (h'.ne h).elim, fun _ => hs⟩).godementMap b).exists_discontinuousMap_eq (ht.2 h)⟩
    rintro ⟨s, rfl⟩
    exact ⟨fun h' => (h'.ne h).elim, fun _ => congrArg (fun φ => φ.app (op ⊤) s)
      ((godementMap_comp _ (K.d q (q + 1)) (b + 1)).symm.trans
        ((congrArg (godementMap · (b + 1)) h0).trans (godementMap_zero (b + 1))))⟩
  · refine ⟨fun _ => ⟨fun h' => (h.not_gt h').elim, fun h' => (h.ne' h').elim⟩, fun _ => ?_⟩
    exact ((isStalkExact_truncatedTermInclusion (Limits.comp_zero (Z := K.X q)) fun U s _ =>
      ⟨fun h' => (h.not_gt h').elim, fun h' => (h.ne' h').elim⟩).godementMap
        b).exists_discontinuousMap_eq (congrArg (fun φ : _ ⟶ godement (K.X q) (b + 1) =>
          φ.app (op ⊤) t) (godementMap_zero (b + 1)))

/-- **The derived global sections of a truncated complex** are the cochains of `RΓ(X, K)` that are
zero in the terms above `m` and that the differential of `K` kills in the term `m`. -/
theorem mem_range_map_truncationInclusion_iff {v : DerivedSections K.X} :
    v ∈ LinearMap.range (map (truncationInclusion K m).f) ↔ ∀ b q : ℕ, (m < q → v b q = 0) ∧
      (m = q → coefficientCoboundary (fun q => K.d q (q + 1)) b q (v b q) = 0) := by
  constructor
  · rintro ⟨u, rfl⟩ b q
    exact exists_godementMap_truncatedTermInclusion_eq_iff.1 ⟨u b q, rfl⟩
  · intro hv
    choose u hu using fun b q => exists_godementMap_truncatedTermInclusion_eq_iff.2 (hv b q)
    exact ⟨u, funext fun b => funext fun q => hu b q⟩

/-- The same for a complex that its terms and differentials give. -/
theorem mem_range_map_truncationInclusion_of_iff {A : ℕ → RationalPresheaf X}
    {d : ∀ q, A q ⟶ A (q + 1)} (hd : ∀ q, d q ≫ d (q + 1) = 0) {v : DerivedSections A} :
    v ∈ LinearMap.range (map (truncationInclusion (.of A d hd) m).f) ↔ ∀ b q : ℕ,
      (m < q → v b q = 0) ∧ (m = q → coefficientCoboundary d b q (v b q) = 0) := by
  refine mem_range_map_truncationInclusion_iff.trans ?_
  simp only [CochainComplex.of_d]

variable (K) in
/-- The truncations grow. -/
theorem range_map_truncationInclusion_mono :
    Monotone fun m => LinearMap.range (map (truncationInclusion K m).f) := by
  refine fun m m' h v hv => mem_range_map_truncationInclusion_iff.2 fun b q => ?_
  have hv := mem_range_map_truncationInclusion_iff.1 hv b q
  refine ⟨fun hq => hv.1 (h.trans_lt hq), fun hq => ?_⟩
  obtain rfl | h := h.eq_or_lt
  · exact hv.2 hq
  · rw [hv.1 (hq ▸ h), map_zero]

end ComparisonTheorems.DeligneWeight.DerivedSections

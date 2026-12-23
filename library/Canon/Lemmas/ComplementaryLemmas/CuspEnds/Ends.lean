/-
The cusps of a discrete group and the punctures of the quotient surface.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.HoroballFilter
import Mathlib.Topology.Homotopy.Lifting

/-!
# The cusps of a discrete group and the punctures of the quotient surface

Let the quotient of the hyperbolic plane by a discrete group without torsion be a compact surface
without a finite set of punctures.

## Main results

* `ComplementaryLemmas.CuspEnds.IsCusp.exists_forall_notMem`: the small horoballs at a cusp leave every
  compact set of the quotient.
* `ComplementaryLemmas.CuspEnds.IsCusp.exists_puncture`: every cusp belongs to a puncture.
* `ComplementaryLemmas.CuspEnds.exists_finite_forall_form_eq_zero`: there are finitely many cusps up to the
  group.
-/

noncomputable section

open Hyperboloid Matrix Set Topology Filter
open scoped unitInterval

namespace ComplementaryLemmas.CuspEnds

attribute [local instance] sheetAction

variable {F : Type*} [TopologicalSpace F] {P : Set F} {Γ : Subgroup (isometryGroup 2)}
  {π : upperSheet 2 → ↥Pᶜ} (hπ : IsQuotientCoveringMap π Γ)

include hπ

/-- A compact set of the quotient is covered by the points below some height. -/
theorem exists_height {C : Set ↥Pᶜ} (hC : IsCompact C) :
    ∃ n : ℕ, ∀ z ∈ C, ∃ ξ, π ξ = z ∧ ξ.1 0 ≤ n := by
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n : ℕ => π '' {ξ | ξ.1 0 < n})
    (fun n => hπ.isOpenQuotientMap.isOpenMap _ (isOpen_lt continuous_height continuous_const))
    (fun z _ => by
      obtain ⟨ξ, rfl⟩ := hπ.surjective z
      obtain ⟨n, hn⟩ := exists_nat_gt (ξ.1 0)
      exact mem_iUnion.2 ⟨n, ξ, hn, rfl⟩)
    (directed_of_isDirected_le fun m n hmn => image_mono fun ξ (hξ : ξ.1 0 < m) =>
      hξ.trans_le (Nat.cast_le.2 hmn))
  refine ⟨n, fun z hz => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := hn hz
  exact ⟨ξ, rfl, le_of_lt hξ⟩

variable [DiscreteTopology Γ] (hΓ : ∀ g : Γ, IsOfFinOrder g → g = 1) {x y : Fin 3 → ℝ}

include hΓ

/-- The small horoballs at a cusp leave every compact set of the quotient. -/
theorem IsCusp.exists_forall_notMem (hx : IsCusp Γ x) {C : Set ↥Pᶜ} (hC : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ : upperSheet 2, -minkowskiForm (n := 2) ξ.1 x < ε → π ξ ∉ C := by
  obtain ⟨n, hn⟩ := exists_height hπ hC
  obtain ⟨c, hc, hc'⟩ := hx.exists_le_apply_zero hΓ
  refine ⟨c / (2 * (n + 1)), by positivity, fun ξ h hξ => ?_⟩
  obtain ⟨ζ, hζ, hζn⟩ := hn _ hξ
  obtain ⟨γ, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1 hζ
  have h1 := apply_zero_le (γ • ξ).2 ((minkowskiForm_mulVec_eq γ.1.2 x x).trans hx.null).le
    (hc.trans_le (hc' γ))
  rw [show minkowskiForm (n := 2) (γ • ξ).1 (γ.1.1.1 *ᵥ x) = minkowskiForm (n := 2) ξ.1 x from
    minkowskiForm_mulVec_eq γ.1.2 ξ.1 x] at h1
  have h2 := form_neg ξ.2 hx.null hx.pos
  rw [lt_div_iff₀ (by positivity)] at h
  have h3 := hc' γ
  have h4 : (γ • ξ).1 0 ≤ n := hζn
  nlinarith

variable [CompactSpace F] [T2Space F] (hP : P.Finite)
  (hloc : ∀ p ∈ P, ∀ U ∈ 𝓝 p, ∃ W ⊆ U, W ∈ 𝓝 p ∧ IsPathConnected (W \ {p}))

include hP hloc

/-- A punctured neighbourhood of a puncture lies in a given horoball at a cusp. -/
theorem IsCusp.exists_puncture_of_pos (hx : IsCusp Γ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ P, ∃ W ∈ 𝓝 p, ∀ z : ↥Pᶜ, z.1 ∈ W →
      ∃ ξ, π ξ = z ∧ -minkowskiForm (n := 2) ξ.1 x < ε := by
  obtain ⟨R, hR⟩ := hx.exists_height_le hΓ (M := ε) hε
  have hC1 : IsCompact (π '' {ξ | ξ.1 0 ≤ R}) :=
    (isCompact_setOf_le R).image hπ.isCoveringMap.continuous
  have hC1' : IsClosed (Subtype.val '' (π '' {ξ | ξ.1 0 ≤ R})) :=
    (hC1.image continuous_subtype_val).isClosed
  have hW : ∀ p ∈ P, ∃ W ∈ 𝓝 p, IsPathConnected (W \ {p}) ∧ W \ {p} ⊆ Pᶜ ∧
      ∀ ξ, (π ξ).1 ∈ W → -minkowskiForm (n := 2) ξ.1 x ≠ ε := fun p hp => by
    obtain ⟨W, hWU, hW, hWc⟩ := hloc p hp ((P \ {p})ᶜ ∩ (Subtype.val '' (π '' {ξ | ξ.1 0 ≤ R}))ᶜ)
      (inter_mem (hP.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
        (hC1'.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => z.2 (hz ▸ hp)))
    refine ⟨W, hW, hWc, fun z hz hzP => (hWU hz.1).1 ⟨hzP, hz.2⟩, fun ξ hξ h => ?_⟩
    obtain ⟨γ, -, hγ⟩ := hR ξ h.ge h.le
    exact (hWU hξ).2 ⟨_, ⟨γ • ξ, hγ, hπ.map_smul γ⟩, rfl⟩
  choose! W hW hWc hWP hWε using hW
  have hC2 : IsCompact (Subtype.val ⁻¹' (⋃ p ∈ P, interior (W p))ᶜ : Set ↥Pᶜ) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff fun z hz => ?_).2
      (isOpen_biUnion fun p _ => isOpen_interior).isClosed_compl.isCompact
    rw [Subtype.range_coe]
    exact fun hzP => hz (mem_biUnion hzP (mem_interior_iff_mem_nhds.2 (hW z hzP)))
  obtain ⟨ε', hε', h'⟩ := hx.exists_forall_notMem hπ hΓ hC2
  obtain ⟨ξ₀, hξ₀⟩ := exists_neg_form_lt hx.null hx.pos (lt_min hε hε')
  obtain ⟨p, hp, h0⟩ := mem_iUnion₂.1 (not_not.1 (h' ξ₀ (hξ₀.trans_le (min_le_right ..))))
  refine ⟨p, hp, W p, hW p hp, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := (hWc p hp).joinedIn (π ξ₀).1 ⟨interior_subset h0, fun h => (π ξ₀).2 (h ▸ hp)⟩
    z.1 ⟨hz, fun h => z.2 (h ▸ hp)⟩
  let c' : C(I, ↥Pᶜ) := ⟨fun t => ⟨c t, hWP p hp (hc t)⟩, by fun_prop⟩
  have hc0 : c' 0 = π ξ₀ := Subtype.ext c.source
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : C(I, upperSheet 2), (∀ t, π (δ t) = c' t) ∧ δ 0 = ξ₀ :=
    ⟨_, congrFun (hπ.isCoveringMap.liftPath_lifts c' ξ₀ hc0), hπ.isCoveringMap.liftPath_zero ..⟩
  refine ⟨δ 1, (hδ 1).trans (Subtype.ext c.target), ?_⟩
  by_contra! h1
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge ((continuous_form x).neg.comp δ.continuous)
    ⟨0, by
      rw [Function.comp_apply, hδ0]
      exact (hξ₀.trans_le (min_le_left ..)).le⟩ ⟨1, h1⟩
  exact hWε p hp (δ t) (by rw [hδ]; exact (hc t).1) ht

/-- Every cusp belongs to a puncture: the punctured neighbourhoods of the puncture come to lie in
all horoballs at the cusp. -/
theorem IsCusp.exists_puncture (hx : IsCusp Γ x) :
    ∃ p ∈ P, ∀ ε > 0, ∃ W ∈ 𝓝 p, ∀ z : ↥Pᶜ, z.1 ∈ W →
      ∃ ξ, π ξ = z ∧ -minkowskiForm (n := 2) ξ.1 x < ε := by
  by_contra! h
  choose! ε hε h using h
  obtain ⟨ε', h1, h2⟩ := (((eventually_all_finite hP).2 fun p hp =>
    Ioo_mem_nhdsGT (hε p hp)).and self_mem_nhdsWithin).exists
  obtain ⟨p, hp, W, hW, h3⟩ := hx.exists_puncture_of_pos hπ hΓ hP hloc h2
  obtain ⟨z, hz, h4⟩ := h p hp W hW
  obtain ⟨ξ, hξ, h5⟩ := h3 z hz
  exact (h4 ξ hξ).not_gt (h5.trans (h1 p hp).2)

/-- **There are finitely many cusps** up to the group: every set of cusps has a finite subset whose
translates have all the directions of the set. -/
theorem exists_finite_forall_form_eq_zero {D : Set (Fin 3 → ℝ)} (hD : ∀ x ∈ D, IsCusp Γ x) :
    ∃ T ⊆ D, T.Finite ∧ ∀ y ∈ D, ∃ x ∈ T, ∃ γ : Γ,
      minkowskiForm (n := 2) (γ.1.1.1 *ᵥ x) y = 0 := by
  obtain rfl | ⟨x₀, hx₀⟩ := D.eq_empty_or_nonempty
  · exact ⟨∅, subset_rfl, finite_empty, fun y hy => hy.elim⟩
  have h0 := fun x hx => (hD x hx).exists_puncture hπ hΓ hP hloc
  have : Nonempty F := ⟨(h0 x₀ hx₀).choose⟩
  choose! f hf hf' using h0
  obtain ⟨T, hTD, hT⟩ := exists_subset_bijOn D f
  refine ⟨T, hTD, .of_finite_image (hP.subset ?_) hT.injOn, fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hf x (hTD hx)
  obtain ⟨x, hx, hxy⟩ := hT.surjOn (mem_image_of_mem f hy)
  refine ⟨x, hx, ?_⟩
  obtain ⟨ε, hε, h⟩ := (hD x (hTD hx)).exists_form_eq_zero hΓ (hD y hy)
  obtain ⟨W₁, hW₁, h₁⟩ := hf' x (hTD hx) 1 one_pos
  obtain ⟨W₂, hW₂, h₂⟩ := hf' y hy (ε / 2) (half_pos hε)
  rw [hxy] at hW₁
  obtain ⟨W, hW, -, hWc⟩ := hloc (f y) (hf y hy) ((P \ {f y})ᶜ ∩ (W₁ ∩ W₂))
    (inter_mem (hP.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl) (inter_mem hW₁ hW₂))
  obtain ⟨z, hz⟩ := hWc.nonempty
  have hzP : z ∈ Pᶜ := fun hzP => (hW hz.1).1 ⟨hzP, hz.2⟩
  obtain ⟨ξ, hξ, h3⟩ := h₁ ⟨z, hzP⟩ (hW hz.1).2.1
  obtain ⟨ζ, hζ, h4⟩ := h₂ ⟨z, hzP⟩ (hW hz.1).2.2
  obtain ⟨γ, rfl⟩ := hπ.apply_eq_iff_mem_orbit.1 (hζ.trans hξ.symm)
  have h5 := hD x (hTD hx)
  refine ⟨γ, h γ ((neg_form_le (γ • ξ).2 ((minkowskiForm_mulVec_eq γ.1.2 x x).trans h5.null)
    (mulVec_zero_pos γ.1.2 h5.null.le h5.pos) (hD y hy).null (hD y hy).pos).trans_lt ?_)⟩
  rw [show minkowskiForm (n := 2) (γ • ξ).1 (γ.1.1.1 *ᵥ x) = minkowskiForm (n := 2) ξ.1 x from
    minkowskiForm_mulVec_eq γ.1.2 ξ.1 x]
  have h6 := form_neg ξ.2 h5.null h5.pos
  have h7 := form_neg (γ • ξ).2 (hD y hy).null (hD y hy).pos
  have h8 : -minkowskiForm (n := 2) (γ • ξ).1 y < ε / 2 := h4
  nlinarith

end ComplementaryLemmas.CuspEnds

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.C1Merge
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc

/-!
# Gluing two complexes of class `C¹` that are compatible on their overlap

Two complexes of class `C¹` become compatible over any compact subset of an open set inside the
first image after homeomorphisms supported in that open set.  Two complexes compatible around the
overlap of two open sets glue to one: the barycentric coordinates of the vertices with small
stars in either set are coordinates in which both complexes are piecewise affine.

## Main results

* `Canon.IsC1Complex.exists_compatible_over`
* `Canon.IsC1Complex.exists_glue`
-/

open Set Filter Geometry Metric Function
open scoped Topology

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- A finite complex has a finite subdivision in which all faces that meet a face over one of
finitely many compact sets lie over the given open set around it. -/
theorem exists_subdivision_mapsTo_star [FiniteDimensional ℝ E] [T2Space M] {ι : Type*} [Finite ι]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {f : E → M} (hf : ContinuousOn f K.space)
    {C O : ι → Set M} (hC : ∀ i, IsCompact (C i)) (hO : ∀ i, IsOpen (O i))
    (hCO : ∀ i, C i ⊆ O i) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ i, ∀ s ∈ K'.faces, ∀ x ∈ convexHull ℝ (s : Set E), f x ∈ C i →
        ∀ v ∈ s, ∀ t ∈ K'.faces, v ∈ t → MapsTo f (convexHull ℝ (t : Set E)) (O i) := by
  have hcpt : IsCompact K.space := by
    rw [SimplicialComplex.space]
    exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hδ : ∀ i, ∃ δ > 0, ∀ x ∈ K.space, f x ∈ C i → ∀ y ∈ K.space, dist x y ≤ δ → f y ∈ O i := by
    intro i
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hf (O i) (hO i)
    have hpre : IsCompact (K.space ∩ f ⁻¹' C i) := hcpt.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed hcpt.isClosed (hC i).isClosed) inter_subset_left
    obtain ⟨δ, hδ, hsub⟩ := hpre.exists_cthickening_subset_open hU fun x hx =>
      (hUeq.subset ⟨hCO i hx.2, hx.1⟩).1
    refine ⟨δ, hδ, fun x hx hxC y hy hxy => (hUeq.superset ⟨hsub ?_, hy⟩).1⟩
    exact mem_cthickening_of_dist_le _ _ _ _ ⟨hx, hxC⟩ (by rwa [dist_comm])
  choose δ hδ0 hδ using hδ
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ i, ε ≤ δ i := by
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, e ≤ δ i := eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδ0 i))
    obtain ⟨e, he, he'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
    exact ⟨e, he, he'⟩
  obtain ⟨K', hK', hsub, hsmall⟩ := exists_isSubdivision_dist_le hK (half_pos hε)
  refine ⟨K', hK', hsub, fun i s hs x hx hxC v hv t ht hvt y hy => ?_⟩
  have hd : dist x y ≤ ε :=
    (dist_triangle x v y).trans ((add_le_add (hsmall s hs x hx v (subset_convexHull ℝ _ hv))
      (hsmall t ht v (subset_convexHull ℝ _ hvt) y hy)).trans (by linarith))
  exact hδ i x (hsub.space_eq ▸ K'.convexHull_subset_space hs hx) hxC y
    (hsub.space_eq ▸ K'.convexHull_subset_space ht hy) (hd.trans (hεδ i))

/-- A point of the space whose coordinates at the vertices of a face are those of a point of
the face is that point. -/
theorem eq_of_bary_eq {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) {x x' : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hx' : x' ∈ K.space)
    (h : ∀ v ∈ s, bary K v x' = bary K v x) : x' = x := by
  classical
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx'
  obtain ⟨-, -, hsum, hrep⟩ := bary_spec hs hx
  obtain ⟨h0, ht0, ht1, htrep⟩ := bary_spec ht hxt
  have hst : ∑ v ∈ s ∪ t, bary K v x' = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_right fun v _ hv => ht0 v hv, ht1]
  have hout : ∀ v ∈ t, v ∉ s → bary K v x' = 0 := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_congr rfl h, hsum, add_eq_left] at hst
    exact fun v hv hvs => (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h0 w).1 hst v
      (Finset.mem_sdiff.2 ⟨hv, hvs⟩)
  calc x' = ∑ v ∈ t, bary K v x' • v := htrep.symm
    _ = ∑ v ∈ s ∪ t, bary K v x' • v := Finset.sum_subset Finset.subset_union_right
        fun v _ hv => by rw [ht0 v hv, zero_smul]
    _ = ∑ v ∈ s, bary K v x' • v := (Finset.sum_subset Finset.subset_union_left fun v hv hvs => by
        rw [hout v ((Finset.mem_union.1 hv).resolve_left hvs) hvs, zero_smul]).symm
    _ = x := (Finset.sum_congr rfl fun v hv => by rw [h v hv]).trans hrep

namespace IsC1Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}

/-- Two complexes of class `C¹` become compatible over a compact subset of an open set inside
the first image and the charts after homeomorphisms supported in that open set. -/
theorem exists_compatible_over [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {O C : Set M} (hO : IsOpen O) (hOf : O ⊆ f '' K.space)
    (hO𝔄 : O ⊆ ⋃ φ ∈ 𝔄, φ.source) (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        K₁.space = K.space ∧ L₁.space = L.space ∧ (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen U ∧ C ⊆ U ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U := by
  classical
  have hchoice : ∀ p : C, ∃ φ ∈ 𝔄, ∃ D : Set M,
      IsCompact D ∧ (p : M) ∈ interior D ∧ D ⊆ φ.source ∩ O := by
    intro p
    obtain ⟨φ, hφ, hp⟩ := mem_iUnion₂.1 (hO𝔄 (hCO p.2))
    obtain ⟨D, hD, hpD, hDs⟩ := exists_compact_between (isCompact_singleton (x := p.1))
      (φ.open_source.inter hO) (singleton_subset_iff.2 ⟨hp, hCO p.2⟩)
    exact ⟨φ, hφ, D, hD, hpD rfl, hDs⟩
  choose φ hφ D hD hpD hDO using hchoice
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun p => interior (D p)) (fun _ => isOpen_interior)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpD ⟨p, hp⟩⟩
  suffices h : ∀ P : Finset C, ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂)
      (Φ Γ : M ≃ₜ M) (U : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        K₁.space = K.space ∧ L₁.space = L.space ∧ (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen U ∧ ⋃ p ∈ P, D p ⊆ U ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U by
    obtain ⟨K₁, L₁, Φ, Γ, U, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h T
    exact ⟨K₁, L₁, Φ, Γ, U, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      hT.trans ((iUnion₂_mono fun p _ => interior_subset).trans h₈), h₉⟩
  intro P
  induction P using Finset.induction with
  | empty =>
    refine ⟨K, L, Homeomorph.refl M, Homeomorph.refl M, ∅, hf, hg, rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, isOpen_empty, by simp, ?_⟩
    rw [IsCompatibleOn, preimage_empty, inter_empty]
    exact ⟨continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩
  | insert p P _ ih =>
    obtain ⟨K₁, L₁, Φ, Γ, U, hf₁, hg₁, hK₁, hL₁, hΦ, hΓ, hU, hPU, hc⟩ := ih
    have hfS : (Φ ∘ f) '' K₁.space = f '' K.space := by
      rw [image_comp, hK₁, image_eq_of_fixed_outside Φ hΦ hOf]
    have hgS : (Γ ∘ g) '' L₁.space = g '' L.space := by
      rw [image_comp, hL₁, image_eq_of_fixed_outside Γ hΓ (hOf.trans hfg)]
    obtain ⟨K₂, L₂, Φ', Γ', U', hf₂, hg₂, hK₂, hL₂, -, -, hΦ', hΓ', hU', hPU', hc'⟩ :=
      hf₁.exists_compatible_step hat hg₁ (hfS.trans_subset (hfg.trans hgS.superset)) hU hc
        (P.finite_toSet.isCompact_biUnion fun q _ => hD q) hPU (hφ p)
        ((φ p).open_source.inter hO) inter_subset_left
        (inter_subset_right.trans (hOf.trans hfS.superset)) (hD p) (hDO p)
    refine ⟨K₂, L₂, Φ.trans Φ', Γ.trans Γ', U', hf₂, hg₂, hK₂.trans hK₁, hL₂.trans hL₁,
      fun q hq => ?_, fun q hq => ?_, hU', ?_, hc'⟩
    · rw [Homeomorph.trans_apply, hΦ q hq, hΦ' q fun h => hq h.2]
    · rw [Homeomorph.trans_apply, hΓ q hq, hΓ' q fun h => hq h.2]
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hPU'

omit [FiniteDimensional ℝ F] in
/-- Two complexes of class `C¹`, compatible on an open set around the closure of the overlap of
two open sets inside the first image, glue to a complex of class `C¹` on a set covered by compact
parts of the two open sets.  Over the first compact part a linear map recovers the points of the
first complex. -/
theorem exists_glue [T2Space M] [CompactSpace M] [Nonempty M] (hf : IsC1Complex 𝔄 K f)
    (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space) {U : Set M} (hU : IsOpen U)
    (hτ : IsCompatibleOn K f L g U) {S P₁ P₂ O₁ O₂ : Set M} (hP₁ : IsCompact P₁)
    (hP₂ : IsCompact P₂) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hPO₁ : P₁ ⊆ O₁) (hPO₂ : P₂ ⊆ O₂)
    (hcov : S ⊆ P₁ ∪ P₂) (hS₁ : S ∩ P₁ ⊆ f '' K.space) (hS₂ : S ∩ P₂ ⊆ g '' L.space)
    (hfS : f '' K.space ⊆ S) (hgS : g '' L.space ∩ O₂ ⊆ S) (hOf : O₁ ∩ O₂ ⊆ f '' K.space)
    (hOU : closure (O₁ ∩ O₂) ⊆ U) :
    ∃ (m : ℕ) (K₃ : SimplicialComplex ℝ (Fin m → ℝ)) (h₃ : (Fin m → ℝ) → M)
      (π : (Fin m → ℝ) →L[ℝ] E),
      IsC1Complex 𝔄 K₃ h₃ ∧ h₃ '' K₃.space = S ∧
        (∀ y ∈ K₃.space, ∀ x ∈ K.space, h₃ y = f x → f x ∈ P₁ → π y = x) ∧
        ∀ A : Set M, IsCutAlong K f A → Disjoint A O₂ → IsCutAlong K₃ h₃ A := by
  classical
  obtain ⟨K', hK'fin, hK'sub, hK'star⟩ := exists_subdivision_mapsTo_star hf.finite
    hf.continuousOn (C := fun b : Bool => bif b then P₁ else closure (O₁ ∩ O₂))
    (O := fun b : Bool => bif b then O₁ else U)
    (Bool.forall_bool.2 ⟨isClosed_closure.isCompact, hP₁⟩) (Bool.forall_bool.2 ⟨hU, hO₁⟩)
    (Bool.forall_bool.2 ⟨hOU, hPO₁⟩)
  obtain ⟨L', hL'fin, hL'sub, hL'star⟩ := exists_subdivision_mapsTo_star hg.finite
    hg.continuousOn (C := fun _ : Unit => P₂) (O := fun _ : Unit => O₂) (fun _ => hP₂)
    (fun _ => hO₂) fun _ => hPO₂
  have hf' := hf.of_isSubdivision hK'fin hK'sub
  have hg' := hg.of_isSubdivision hL'fin hL'sub
  -- the vertices with small stars
  set VK : Finset E := (hK'fin.toFinset.biUnion id).filter fun v =>
    ∀ t ∈ K'.faces, v ∈ t → MapsTo f (convexHull ℝ (t : Set E)) O₁
  set VL : Finset E₂ := (hL'fin.toFinset.biUnion id).filter fun v =>
    ∀ t ∈ L'.faces, v ∈ t → MapsTo g (convexHull ℝ (t : Set E₂)) O₂
  have hVKO : ∀ v ∈ VK, ∀ t ∈ K'.faces, v ∈ t → MapsTo f (convexHull ℝ (t : Set E)) O₁ :=
    fun v hv => (Finset.mem_filter.1 hv).2
  have hVLO : ∀ v ∈ VL, ∀ t ∈ L'.faces, v ∈ t → MapsTo g (convexHull ℝ (t : Set E₂)) O₂ :=
    fun v hv => (Finset.mem_filter.1 hv).2
  let KA : SimplicialComplex ℝ E :=
    { faces := {s ∈ K'.faces | s ⊆ VK}
      isRelLowerSet_faces := fun _ hs => ⟨K'.nonempty_of_mem_faces hs.1,
        fun _ hts ht => ⟨K'.down_closed hs.1 hts ht, hts.trans hs.2⟩⟩
      indep := fun hs => K'.indep hs.1
      inter_subset_convexHull := fun hs ht => K'.inter_subset_convexHull hs.1 ht.1 }
  let LA : SimplicialComplex ℝ E₂ :=
    { faces := {s ∈ L'.faces | s ⊆ VL}
      isRelLowerSet_faces := fun _ hs => ⟨L'.nonempty_of_mem_faces hs.1,
        fun _ hts ht => ⟨L'.down_closed hs.1 hts ht, hts.trans hs.2⟩⟩
      indep := fun hs => L'.indep hs.1
      inter_subset_convexHull := fun hs ht => L'.inter_subset_convexHull hs.1 ht.1 }
  let KU : SimplicialComplex ℝ E :=
    { faces := {s ∈ K'.faces | MapsTo f (convexHull ℝ (s : Set E)) U}
      isRelLowerSet_faces := fun s hs => ⟨K'.nonempty_of_mem_faces hs.1, fun t hts ht =>
        ⟨K'.down_closed hs.1 hts ht,
          hs.2.mono_left (convexHull_mono (Finset.coe_subset.2 hts))⟩⟩
      indep := fun hs => K'.indep hs.1
      inter_subset_convexHull := fun hs ht => K'.inter_subset_convexHull hs.1 ht.1 }
  have hKA : ∀ x ∈ KA.space, x ∈ K'.space ∧ f x ∈ O₁ := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs.1
    exact ⟨K'.convexHull_subset_space hs.1 hxs, hVKO v (hs.2 hv) s hs.1 hv hxs⟩
  have hLA : ∀ y ∈ LA.space, y ∈ L'.space ∧ g y ∈ O₂ := fun y hy => by
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨v, hv⟩ := L'.nonempty_of_mem_faces hs.1
    exact ⟨L'.convexHull_subset_space hs.1 hys, hVLO v (hs.2 hv) s hs.1 hv hys⟩
  have hKP : ∀ s ∈ K'.faces, ∀ x ∈ convexHull ℝ (s : Set E), f x ∈ P₁ → s ⊆ VK :=
    fun s hs x hx hxP v hv => Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨s, hK'fin.mem_toFinset.2 hs, hv⟩, hK'star true s hs x hx hxP v hv⟩
  have hLP : ∀ s ∈ L'.faces, ∀ y ∈ convexHull ℝ (s : Set E₂), g y ∈ P₂ → s ⊆ VL :=
    fun s hs y hy hyP v hv => Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨s, hL'fin.mem_toFinset.2 hs, hv⟩, hL'star () s hs y hy hyP v hv⟩
  have hKUmem : ∀ x ∈ K'.space, f x ∈ O₁ ∩ O₂ → x ∈ KU.space := fun x hx hxO => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs
    exact SimplicialComplex.mem_space_iff.2
      ⟨s, ⟨hs, hK'star false s hs x hxs (subset_closure hxO) v hv s hs hv⟩, hxs⟩
  -- the change of complexes over the overlap
  set τ : E → E₂ := fun x => invFunOn g L.space (f x)
  have hτmem : ∀ x ∈ K'.space, τ x ∈ L'.space ∧ g (τ x) = f x := fun x hx => by
    have h := hfg (mem_image_of_mem f (hK'sub.space_eq ▸ hx))
    exact ⟨hL'sub.space_eq.symm ▸ invFunOn_mem h, invFunOn_eq h⟩
  have hKUK : KU.space ⊆ K'.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact K'.convexHull_subset_space hs.1 hxs
  have hKUfin : KU.faces.Finite := hK'fin.subset fun s hs => hs.1
  have hτU : IsPiecewiseAffineOn τ KU.space := hτ.mono fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨hK'sub.space_eq ▸ hKUK hx, hs.2 hxs⟩
  obtain ⟨-, τi, -, -, hτi, hτleft⟩ := exists_inverse_of_injOn hKUfin hτU fun a ha b hb hab =>
    hf'.injOn (hKUK ha) (hKUK hb) (by
      rw [← (hτmem a (hKUK ha)).2, hab, (hτmem b (hKUK hb)).2])
  have hKUc : IsCompact KU.space := by
    rw [SimplicialComplex.space]
    exact hKUfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  -- the coordinates
  let cK : E → M → ℝ := fun v p =>
    if p ∈ f '' K'.space then bary K' v (invFunOn f K'.space p) else 0
  let cL : E₂ → M → ℝ := fun v p =>
    if p ∈ g '' L'.space then bary L' v (invFunOn g L'.space p) else 0
  have hcK : ∀ v, ∀ x ∈ K'.space, cK v (f x) = bary K' v x := fun v x hx => by
    simp only [cK, if_pos (mem_image_of_mem f hx), hf'.injOn.leftInvOn_invFunOn hx]
  have hcL : ∀ v, ∀ y ∈ L'.space, cL v (g y) = bary L' v y := fun v y hy => by
    simp only [cL, if_pos (mem_image_of_mem g hy), hg'.injOn.leftInvOn_invFunOn hy]
  have hcKO : ∀ v ∈ VK, ∀ p, cK v p ≠ 0 → ∃ x ∈ K'.space, f x = p ∧ p ∈ O₁ := by
    intro v hv p hp
    by_cases hpi : p ∈ f '' K'.space
    swap
    · exact absurd (if_neg hpi) hp
    obtain ⟨x, hx, rfl⟩ := hpi
    rw [hcK v x hx] at hp
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨x, hx, rfl, hVKO v hv s hs (by_contra fun h => hp ((bary_spec hs hxs).2.1 v h)) hxs⟩
  have hcLO : ∀ v ∈ VL, ∀ p, cL v p ≠ 0 → p ∈ O₂ := by
    intro v hv p hp
    by_cases hpi : p ∈ g '' L'.space
    swap
    · exact absurd (if_neg hpi) hp
    obtain ⟨y, hy, rfl⟩ := hpi
    rw [hcL v y hy] at hp
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact hVLO v hv s hs (by_contra fun h => hp ((bary_spec hs hys).2.1 v h)) hys
  have hbK : ∀ v, IsPiecewiseAffineOn (bary K' v) K'.space := fun v =>
    (isPiecewiseAffineOn_vertexMap hK'fin _).congr fun x hx => bary_eq_vertexMap v hx
  have hbL : ∀ v, IsPiecewiseAffineOn (bary L' v) L'.space := fun v =>
    (isPiecewiseAffineOn_vertexMap hL'fin _).congr fun x hx => bary_eq_vertexMap v hx
  have hKAK : KA.space ⊆ K'.space := fun x hx => (hKA x hx).1
  have hLAL : LA.space ⊆ L'.space := fun y hy => (hLA y hy).1
  have hKAfin : KA.faces.Finite := hK'fin.subset fun s hs => hs.1
  have hLAfin : LA.faces.Finite := hL'fin.subset fun s hs => hs.1
  have hfA : IsC1Complex 𝔄 KA f := hf'.of_exists_face hKAfin
    fun s hs => ⟨s, hs.1, subset_convexHull ℝ _⟩
  have hgA : IsC1Complex 𝔄 LA g := hg'.of_exists_face hLAfin
    fun s hs => ⟨s, hs.1, subset_convexHull ℝ _⟩
  have hKK : ∀ v, IsPiecewiseAffineOn (fun x => cK v (f x)) KA.space := fun v =>
    ((hbK v).mono hKAK).congr fun x hx => hcK v x (hKAK hx)
  have hLL : ∀ v, IsPiecewiseAffineOn (fun y => cL v (g y)) LA.space := fun v =>
    ((hbL v).mono hLAL).congr fun y hy => hcL v y (hLAL hy)
  have hKL : ∀ v ∈ VL, IsPiecewiseAffineOn (fun x => cL v (f x)) KA.space := by
    intro v hv
    have hzero : IsClosed (g '' {y ∈ L'.space | bary L' v y = 0}) :=
      ((hg'.isCompact_space.of_isClosed_subset ((hbL v).1.preimage_isClosed_of_isClosed
        hg'.isCompact_space.isClosed isClosed_singleton) inter_subset_left).image_of_continuousOn
          (hg'.continuousOn.mono inter_subset_left)).isClosed
    refine isPiecewiseAffineOn_of_finite_cover (s := fun b : Bool => bif b then KU.space
      else KA.space ∩ f ⁻¹' (g '' {y ∈ L'.space | bary L' v y = 0}))
      (Bool.forall_bool.2 ⟨hfA.continuousOn.preimage_isClosed_of_isClosed
        hfA.isCompact_space.isClosed hzero, hKUc.isClosed⟩) (fun x hx => ?_) ?_
    · obtain ⟨hxK, hxO⟩ := hKA x hx
      by_cases h0 : cL v (f x) = 0
      · refine mem_iUnion.2 ⟨false, hx, τ x, ⟨(hτmem x hxK).1, ?_⟩, (hτmem x hxK).2⟩
        rw [← hcL v _ (hτmem x hxK).1, (hτmem x hxK).2, h0]
      · exact mem_iUnion.2 ⟨true, hKUmem x hxK ⟨hxO, hcLO v hv _ h0⟩⟩
    · rintro (_ | _)
      · refine (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx => ?_
        obtain ⟨-, -, y, ⟨hy, hy0⟩, hyx⟩ := hx
        simp [← hyx, hcL v y hy, hy0]
      · refine ((hbL v).comp (hτU.mono inter_subset_right)
          fun x hx => (hτmem x (hKAK hx.1)).1).congr fun x hx => ?_
        rw [comp_apply, ← hcL v _ (hτmem x (hKAK hx.1)).1, (hτmem x (hKAK hx.1)).2]
  have hLK : ∀ v ∈ VK, IsPiecewiseAffineOn (fun y => cK v (g y)) LA.space := by
    intro v hv
    have hzero : IsClosed (f '' {x ∈ K'.space | bary K' v x = 0}) :=
      ((hf'.isCompact_space.of_isClosed_subset ((hbK v).1.preimage_isClosed_of_isClosed
        hf'.isCompact_space.isClosed isClosed_singleton) inter_subset_left).image_of_continuousOn
          (hf'.continuousOn.mono inter_subset_left)).isClosed
    refine isPiecewiseAffineOn_of_finite_cover (s := fun b : Bool => bif b then
      LA.space ∩ g ⁻¹' (f '' KU.space) else LA.space ∩ g ⁻¹'
        (f '' {x ∈ K'.space | bary K' v x = 0} ∪ (interior (f '' K'.space))ᶜ))
      (Bool.forall_bool.2 ⟨hgA.continuousOn.preimage_isClosed_of_isClosed
        hgA.isCompact_space.isClosed (hzero.union isOpen_interior.isClosed_compl),
        hgA.continuousOn.preimage_isClosed_of_isClosed hgA.isCompact_space.isClosed
          (hKUc.image_of_continuousOn (hf'.continuousOn.mono hKUK)).isClosed⟩) (fun y hy => ?_) ?_
    · by_cases h0 : cK v (g y) = 0
      · by_cases hyi : g y ∈ f '' K'.space
        · obtain ⟨x, hx, hxy⟩ := hyi
          exact mem_iUnion.2 ⟨false, hy, .inl ⟨x, ⟨hx, by rw [← hcK v x hx, hxy, h0]⟩, hxy⟩⟩
        · exact mem_iUnion.2 ⟨false, hy, .inr fun h => hyi (interior_subset h)⟩
      · obtain ⟨x, hx, hxy, hyO⟩ := hcKO v hv _ h0
        exact mem_iUnion.2
          ⟨true, hy, x, hKUmem x hx (hxy.symm ▸ ⟨hyO, (hLA y hy).2⟩), hxy⟩
    · rintro (_ | _)
      · refine (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun y hy => ?_
        obtain ⟨hyA, -, ⟨x, ⟨hx, hx0⟩, hxy⟩ | hyi⟩ := hy
        · simp [← hxy, hcK v x hx, hx0]
        · by_contra h0
          obtain ⟨x, hx, hxy, hyO⟩ := hcKO v hv _ h0
          refine hyi (interior_maximal ?_ (hO₁.inter hO₂) ⟨hyO, (hLA y hyA).2⟩)
          exact hK'sub.space_eq.symm ▸ hOf
      · have hmem : LA.space ∩ (LA.space ∩ g ⁻¹' (f '' KU.space)) ⊆ τ '' KU.space := by
          rintro y ⟨hy, -, x, hx, hxy⟩
          refine ⟨x, hx, hg'.injOn (hτmem x (hKUK hx)).1 (hLAL hy) ?_⟩
          rw [(hτmem x (hKUK hx)).2, hxy]
        refine ((hbK v).comp (hτi.mono hmem) fun y hy => ?_).congr fun y hy => ?_
        · obtain ⟨x, hx, hxy⟩ := hmem hy
          rw [← hxy, hτleft hx]
          exact hKUK hx
        · obtain ⟨x, hx, hxy⟩ := hmem hy
          rw [comp_apply, ← hxy, hτleft hx, ← hcK v x (hKUK hx), (hτmem x (hKUK hx)).2]
  -- enumeration and injectivity
  set ι := (VK : Set E) ⊕ (VL : Set E₂)
  set ν := Fintype.equivFin ι
  let coord : M → Fin (Fintype.card ι) → ℝ := fun p i =>
    Sum.elim (fun v : (VK : Set E) => cK v p) (fun v : (VL : Set E₂) => cL v p) (ν.symm i)
  have hcoordK : ∀ p (v : E) (hv : v ∈ VK), coord p (ν (.inl ⟨v, hv⟩)) = cK v p :=
    fun p v hv => by simp [coord]
  have hcoordL : ∀ p (v : E₂) (hv : v ∈ VL), coord p (ν (.inr ⟨v, hv⟩)) = cL v p :=
    fun p v hv => by simp [coord]
  have himg : f '' KA.space ∪ g '' LA.space = S := by
    refine subset_antisymm (union_subset ?_ ?_) fun p hp => ?_
    · exact (image_mono (hKAK.trans hK'sub.space_eq.subset)).trans hfS
    · rintro _ ⟨y, hy, rfl⟩
      exact hgS ⟨mem_image_of_mem g (hL'sub.space_eq ▸ hLAL hy), (hLA y hy).2⟩
    · rcases hcov hp with hp' | hp'
      · obtain ⟨x, hx, rfl⟩ := hS₁ ⟨hp, hp'⟩
        obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hK'sub.space_eq.symm ▸ hx)
        exact .inl ⟨x, SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hKP s hs x hxs hp'⟩, hxs⟩, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hS₂ ⟨hp, hp'⟩
        obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (hL'sub.space_eq.symm ▸ hy)
        exact .inr ⟨y, SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hLP s hs y hys hp'⟩, hys⟩, rfl⟩
  have hinj : InjOn coord (f '' KA.space ∪ g '' LA.space) := by
    intro p hp p' _ hpp
    have hK : ∀ v ∈ VK, cK v p = cK v p' := fun v hv => by
      rw [← hcoordK p v hv, ← hcoordK p' v hv, hpp]
    have hL : ∀ v ∈ VL, cL v p = cL v p' := fun v hv => by
      rw [← hcoordL p v hv, ← hcoordL p' v hv, hpp]
    rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨s, ⟨hs, hsV⟩, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨v₀, hv₀, hne⟩ : ∃ v ∈ s, bary K' v x ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [(bary_spec hs hxs).2.2.1]; exact one_ne_zero)
      have hval : ∀ v ∈ s, cK v p' = bary K' v x := fun v hv =>
        (hK v (hsV hv)).symm.trans (hcK v x (hKAK hx))
      obtain ⟨x', hx', rfl, -⟩ := hcKO v₀ (hsV hv₀) p' (by rw [hval v₀ hv₀]; exact hne)
      exact congrArg f (eq_of_bary_eq hs hxs hx'
        fun v hv => (hcK v x' hx').symm.trans (hval v hv)).symm
    · obtain ⟨s, ⟨hs, hsV⟩, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨v₀, hv₀, hne⟩ : ∃ v ∈ s, bary L' v y ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [(bary_spec hs hys).2.2.1]; exact one_ne_zero)
      have hval : ∀ v ∈ s, cL v p' = bary L' v y := fun v hv =>
        (hL v (hsV hv)).symm.trans (hcL v y (hLAL hy))
      by_cases hpi : p' ∈ g '' L'.space
      swap
      · exact absurd ((hval v₀ hv₀).symm.trans (if_neg hpi)) hne
      obtain ⟨y', hy', rfl⟩ := hpi
      exact congrArg g (eq_of_bary_eq hs hys hy'
        fun v hv => (hcL v y' hy').symm.trans (hval v hv)).symm
  obtain ⟨K₃, hK₃, hs₃, hcut⟩ := hfA.exists_merge hgA (Φ := coord)
    (isPiecewiseAffineOn_pi fun i => by
      rcases h : ν.symm i with v | v <;> simp only [coord, comp_apply, h, Sum.elim_inl, Sum.elim_inr]
      exacts [hKK v, hKL v v.2])
    (isPiecewiseAffineOn_pi fun i => by
      rcases h : ν.symm i with v | v <;> simp only [coord, comp_apply, h, Sum.elim_inl, Sum.elim_inr]
      exacts [hLK v v.2, hLL v]) hinj
  set h₃ := invFunOn coord (f '' KA.space ∪ g '' LA.space)
  have hback : ∀ y ∈ K₃.space, coord (h₃ y) = y := fun y hy => invFunOn_eq (hs₃.subset hy)
  refine ⟨_, K₃, h₃, ∑ v : (VK : Set E), (ContinuousLinearMap.proj (ν (.inl v))).smulRight (v : E),
    hK₃, ?_, fun y hy x hx hyx hxP => ?_, fun A hA hAO => hcut A
      (hA.of_exists_face fun s hs => hK'sub.exists_face s hs.1) fun y hy hyA =>
        absurd (hLA y hy).2 (disjoint_left.1 hAO hyA)⟩
  · rw [hs₃, image_image]
    exact ((image_congr fun p hp => hinj.leftInvOn_invFunOn hp).trans (image_id _)).trans himg
  · rw [← hK'sub.space_eq] at hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    have hsV := hKP s hs x hxs hxP
    obtain ⟨-, hs0, -, hrep⟩ := bary_spec hs hxs
    rw [sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    calc ∑ v : (VK : Set E), y (ν (.inl v)) • (v : E)
        = ∑ v : (VK : Set E), bary K' v x • (v : E) := Finset.sum_congr rfl fun v _ => by
          rw [← hback y hy, hyx, hcoordK (f x) v v.2, hcK _ x hx]
      _ = ∑ v ∈ VK, bary K' v x • v := (Finset.sum_coe_sort VK fun v => bary K' v x • v)
      _ = ∑ v ∈ s, bary K' v x • v :=
          (Finset.sum_subset hsV fun v _ hv => by rw [hs0 v hv, zero_smul]).symm
      _ = x := hrep

end IsC1Complex

end Canon

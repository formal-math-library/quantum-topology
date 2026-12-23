import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step

/-!
# Uniqueness of complexes of class `C¹` that carry a straight set

Two complexes of class `C¹` onto a compact manifold, in each of which a set is the image of a union
of cells, have piecewise-linearly homeomorphic spaces by a map carrying the one union of cells to
the other, if the set is straight in a chart near each point. Composed with the second map it is
homotopic to the first.

Route: the method of Whitehead; the displacements keep the set, as it is straight in the chart.

## Main results

* `Canon.IsC1Complex.exists_compatible_straight`
* `Canon.IsC1Complex.exists_piecewiseAffine_straight`
-/

open Set Filter Geometry Metric Function
open scoped Topology

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

namespace IsC1Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M} {Z : Set M} {A : Set E} {A₂ : Set E₂}

/-- Two complexes of class `C¹` onto a compact space become compatible after homeomorphisms
homotopic to the identity which keep a set that is straight in a chart near each point and the
image of unions of cells of both. -/
theorem exists_compatible_straight [T2Space M] [CompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hfA : f '' A = Z) (hgA : g '' A₂ = Z)
    (hZ : ∀ p, ∃ φ ∈ 𝔄, ∃ (O : Set M) (G : Type) (_ : NormedAddCommGroup G)
      (_ : NormedSpace ℝ G) (_ : CompleteSpace G) (Λ : F →L[ℝ] G) (a : G),
      IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧ ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        (Φ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
        (Γ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
        (∀ p, Φ p ∈ Z ↔ p ∈ Z) ∧ (∀ p, Γ p ∈ Z ↔ p ∈ Z) ∧
        IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) univ := by
  classical
  have hchoice : ∀ p, ∃ φ ∈ 𝔄, ∃ (O : Set M) (G : Type) (_ : NormedAddCommGroup G)
      (_ : NormedSpace ℝ G) (_ : CompleteSpace G) (Λ : F →L[ℝ] G) (a : G) (C : Set M),
      IsOpen O ∧ IsCompact C ∧ p ∈ interior C ∧ C ⊆ O ∧ O ⊆ φ.source ∧
        ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a := fun p => by
    obtain ⟨φ, hφ, O, G, i₁, i₂, i₃, Λ, a, hO, hp, hOφ, hΛ⟩ := hZ p
    obtain ⟨C, hC, hpC, hCO⟩ := exists_compact_between (isCompact_singleton (x := p)) hO
      (singleton_subset_iff.2 hp)
    exact ⟨φ, hφ, O, G, i₁, i₂, i₃, Λ, a, C, hO, hC, hpC rfl, hCO, hOφ, hΛ⟩
  choose φ hφ O G i₁ i₂ i₃ Λ a C hO hC hpC hCO hOφ hΛ using hchoice
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (C p))
    (fun _ => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, hpC p⟩
  suffices h : ∀ P : Finset M, ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂)
      (Φ Γ : M ≃ₜ M) (U : Set M), IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        (Φ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
        (Γ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
        (∀ p, Φ p ∈ Z ↔ p ∈ Z) ∧ (∀ p, Γ p ∈ Z ↔ p ∈ Z) ∧
        IsOpen U ∧ ⋃ p ∈ P, C p ⊆ U ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U by
    obtain ⟨K₁, L₁, Φ, Γ, U, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, hCU, hc⟩ := h T
    refine ⟨K₁, L₁, Φ, Γ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hc.mono fun z hz => ⟨hz.1, hCU ?_⟩⟩
    exact iUnion₂_mono (fun p _ => interior_subset) (hT (mem_univ _))
  intro P
  induction P using Finset.induction with
  | empty =>
    refine ⟨K, L, Homeomorph.refl M, Homeomorph.refl M, ∅, hf, hg,
      ⟨rfl, fun s hs => ⟨s, hs, subset_convexHull ℝ _⟩⟩,
      ⟨rfl, fun s hs => ⟨s, hs, subset_convexHull ℝ _⟩⟩, .refl _, .refl _, fun _ => Iff.rfl,
      fun _ => Iff.rfl, isOpen_empty, by simp, ?_⟩
    rw [IsCompatibleOn, preimage_empty, inter_empty]
    exact ⟨continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩
  | insert p P _ ih =>
    obtain ⟨K₁, L₁, Φ, Γ, U, hf₁, hg₁, hK₁, hL₁, hΦ, hΓ, hΦZ, hΓZ, hU, hPU, hc⟩ := ih
    have hfS : (Φ ∘ f) '' K₁.space = univ := by
      rw [image_comp, hK₁.space_eq, hfs, image_univ, EquivLike.range_eq_univ]
    have hgS : (Γ ∘ g) '' L₁.space = univ := by
      rw [image_comp, hL₁.space_eq, hgs, image_univ, EquivLike.range_eq_univ]
    obtain ⟨K₂, L₂, Φ', Γ', U', hf₂, hg₂, hK₂, hL₂, hΦ', hΓ', -, -, hU', hPU', hc', hkeep, -⟩ :=
      hf₁.exists_compatible_step_straight hat hg₁ (hfS.trans hgS.symm).subset hU hc
        (P.finite_toSet.isCompact_biUnion fun q _ => hC q) hPU (hφ p) (hO p) (hOφ p)
        (hfS.symm ▸ subset_univ _) (hC p) (hCO p)
    have hΦim : Φ '' Z = Z := by
      refine subset_antisymm (image_subset_iff.2 fun q hq => (hΦZ q).2 hq) fun q hq => ?_
      exact ⟨Φ.symm q, (hΦZ _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply q⟩
    have hΓim : Γ '' Z = Z := by
      refine subset_antisymm (image_subset_iff.2 fun q hq => (hΓZ q).2 hq) fun q hq => ?_
      exact ⟨Γ.symm q, (hΓZ _).1 (by rwa [Γ.apply_symm_apply]), Γ.apply_symm_apply q⟩
    have hkeep' := @hkeep (G p) (i₁ p) (i₂ p) (i₃ p) (Λ p) (a p) Z A A₂
      (hA.of_isSubdivision hK₁) (hA₂.of_isSubdivision hL₁)
      (fun q _ => by rw [image_comp, hfA, hΦim]) (fun q _ => by rw [image_comp, hgA, hΓim])
      (hΛ p)
    refine ⟨K₂, L₂, Φ.trans Φ', Γ.trans Γ', U', hf₂, hg₂, hK₂.trans hK₁, hL₂.trans hL₁,
      ?_, ?_, fun q => (hkeep' (Φ q)).1.trans (hΦZ q), fun q => (hkeep' (Γ q)).2.trans (hΓZ q),
      hU', ?_, hc'⟩
    · obtain ⟨F⟩ := hΦ'
      simpa using ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ hΦ
    · obtain ⟨F⟩ := hΓ'
      simpa using ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ hΓ
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hPU'

/-- **Uniqueness with a straight set.** Two complexes of class `C¹` onto a compact space, in each
of which a set straight in a chart near each point is the image of a union of cells, have
piecewise-linearly homeomorphic spaces, by a map carrying the one union of cells to the other
under which the maps are homotopic. -/
theorem exists_piecewiseAffine_straight [T2Space M] [CompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hfA : f '' A = Z) (hgA : g '' A₂ = Z)
    (hZ : ∀ p, ∃ φ ∈ 𝔄, ∃ (O : Set M) (G : Type) (_ : NormedAddCommGroup G)
      (_ : NormedSpace ℝ G) (_ : CompleteSpace G) (Λ : F →L[ℝ] G) (a : G),
      IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧ ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a) :
    ∃ (τ : E → E₂) (τi : E₂ → E),
      IsPiecewiseAffineOn τ K.space ∧ IsPiecewiseAffineOn τi L.space ∧
        MapsTo τ K.space L.space ∧ MapsTo τi L.space K.space ∧
        LeftInvOn τi τ K.space ∧ RightInvOn τi τ L.space ∧ τ '' A = A₂ ∧
        ∃ H : unitInterval × E → M, ContinuousOn H (univ ×ˢ K.space) ∧
          ∀ z ∈ K.space, H (0, z) = f z ∧ H (1, z) = g (τ z) := by
  classical
  obtain ⟨K₁, L₁, Φ, Γ, hf₁, hg₁, hsub, hLsub, hΦ, hΓ, hΦZ, hΓZ, hc⟩ :=
    hf.exists_compatible_straight hat hg hfs hgs hA hA₂ hfA hgA hZ
  have hK₁ := hsub.space_eq
  have hL₁ := hLsub.space_eq
  set τ := fun z => invFunOn (Γ ∘ g) L₁.space (Φ (f z)) with hτdef
  have hτ' : IsPiecewiseAffineOn τ K₁.space := hc.mono fun z hz => ⟨hz, mem_univ _⟩
  have hτmem : ∀ z ∈ K.space, τ z ∈ L.space ∧ Γ (g (τ z)) = Φ (f z) := fun z _ => by
    have h : Φ (f z) ∈ (Γ ∘ g) '' L₁.space := by
      rw [image_comp, hL₁, hgs, image_univ, EquivLike.range_eq_univ]
      exact mem_univ _
    exact ⟨hL₁ ▸ invFunOn_mem h, invFunOn_eq h⟩
  have hinj : InjOn τ K₁.space := fun x hx y hy hxy => hf₁.injOn hx hy <| by
    simp only [comp_apply, ← (hτmem x (hK₁ ▸ hx)).2, ← (hτmem y (hK₁ ▸ hy)).2, hxy]
  obtain ⟨-, τi, -, -, hτi, hleft⟩ := exists_inverse_of_injOn hf₁.finite hτ' hinj
  rw [hK₁] at hτ' hinj hleft
  have himg : τ '' K₁.space = L.space := by
    rw [hK₁]
    refine subset_antisymm (image_subset_iff.2 fun z hz => (hτmem z hz).1) fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ : Φ.symm (Γ (g y)) ∈ f '' K.space := hfs ▸ mem_univ _
    refine ⟨z, hz, hg.injOn (hτmem z hz).1 hy (Γ.injective ?_)⟩
    rw [(hτmem z hz).2, hzy, Φ.apply_symm_apply]
  rw [hK₁] at himg
  have hmaps' : MapsTo τi L.space K.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rwa [hleft hz]
  have hright : RightInvOn τi τ L.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hleft hz]
  have hmemZ : ∀ z ∈ K.space, g (τ z) ∈ Z ↔ f z ∈ Z := fun z hz => by
    rw [← hΓZ, (hτmem z hz).2, hΦZ]
  refine ⟨τ, τi, hτ', by simpa [hK₁, himg] using hτi, fun z hz => (hτmem z hz).1, hmaps', hleft,
    hright, ?_, ?_⟩
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
    · obtain ⟨y, hy, hyz⟩ : g (τ z) ∈ g '' A₂ :=
        hgA.symm ▸ (hmemZ z (hA.subset hz)).2 (hfA ▸ mem_image_of_mem f hz)
      show τ z ∈ A₂
      rwa [← hg.injOn (hA₂.subset hy) (hτmem z (hA.subset hz)).1 hyz]
    · have hyL := hA₂.subset hy
      obtain ⟨x, hx, hxy⟩ : f (τi y) ∈ f '' A := hfA.symm ▸ (hmemZ _ (hmaps' hyL)).1 (by
        rw [hright hyL]
        exact hgA ▸ mem_image_of_mem g hy)
      refine ⟨τi y, ?_, hright hyL⟩
      rwa [← hf.injOn (hA.subset hx) (hmaps' hyL) hxy]
  let fK : C(K.space, M) := ⟨K.space.domRestrict f,
    continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩
  let gK : C(K.space, M) := ⟨K.space.domRestrict (g ∘ τ), continuousOn_iff_continuous_domRestrict.1
    (hg.continuousOn.comp hτ'.1 fun z hz => (hτmem z hz).1)⟩
  have hkey : (Φ : C(M, M)).comp fK = (Γ : C(M, M)).comp gK :=
    ContinuousMap.ext fun z => (hτmem z z.2).2.symm
  have h₁ := hΦ.comp (ContinuousMap.Homotopic.refl fK)
  have h₂ := hΓ.comp (ContinuousMap.Homotopic.refl gK)
  simp only [ContinuousMap.id_comp] at h₁ h₂
  obtain ⟨G⟩ := h₁.symm.trans (hkey ▸ h₂)
  let H : unitInterval × E → M := fun x =>
    if hx : x.2 ∈ K.space then G (x.1, ⟨x.2, hx⟩) else f x.2
  have hHG : ∀ (t : unitInterval) (z : E) (hz : z ∈ K.space), H (t, z) = G (t, ⟨z, hz⟩) :=
    fun t z hz => dif_pos hz
  refine ⟨H, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2.2))).congr fun x => ?_
    exact (hHG _ _ x.2.2).symm
  · rw [hHG _ _ hz]
    exact G.apply_zero _
  · rw [hHG _ _ hz]
    exact G.apply_one _

end IsC1Complex

end Canon

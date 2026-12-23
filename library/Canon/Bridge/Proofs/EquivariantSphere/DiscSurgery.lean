/-
Surgery of a sphere along a disc which is transverse to it.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Bicollar
import Canon.Bridge.Proofs.EquivariantSphere.Surgery
import Canon.Lemmas.Manifold3.EquivariantSphere.FlatCharts
import Canon.NormalSurfaces.BallJoins.Proofs.Crosscut

/-!
# Surgery along a transverse disc

Let a disc be flat inside, meet a bicollared sphere which bounds no ball in its rim alone and
stand on it there as a half plane on a plane.  The rim cuts the sphere into two discs.  Each
makes with the disc a flat, hence bicollared, sphere, and one of these spheres bounds no ball.

## Main results

* `EquivariantSphere.exists_surgery`
-/

open Set Metric Topology Manifold3

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {X : Type*} [TopologicalSpace X]

variable [T2Space X]

omit [T2Space X] in
/-- A copy of space in product coordinates sees a sphere of a disc and a side of the sphere as
flat. -/
private theorem flat_union {d e : closedBall (0 : E2) 1 → X} {ψ : (ℝ × ℝ) × ℝ → X}
    (hψ : IsOpenEmbedding ψ) (hD : ∀ v, ψ v ∈ range d ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2)
    (he : ∀ v, ψ v ∈ range e ↔ v.1.2 = 0 ∧ 0 ≤ v.1.1) :
    ∃ φ : E3 → X, IsOpenEmbedding φ ∧ ψ 0 ∈ range φ ∧
      φ ⁻¹' (range d ∪ range e) = {x | x 2 = 0} :=
  exists_flat_chart_of_corner hψ fun v => by
    rw [mem_union, hD, he]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [h]; exact min_eq_left h'
      · rw [h]; exact min_eq_right h'
    · intro h
      rcases le_total v.1.1 v.1.2 with hl | hl
      · rw [min_eq_left hl] at h
        exact Or.inl ⟨h, h ▸ hl⟩
      · rw [min_eq_right hl] at h
        exact Or.inr ⟨h, h ▸ hl⟩

/-- The rim of a disc on a sphere cuts the sphere into two discs. -/
private theorem exists_sides {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    {d : closedBall (0 : E2) 1 → X} (hd : IsEmbedding d)
    (hD : d '' {p | ‖(p : E2)‖ = 1} ⊆ range fun s => c (s, 0)) :
    ∃ e e' : closedBall (0 : E2) 1 → X, IsEmbedding e ∧ IsEmbedding e' ∧
      e '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1} ∧
      e' '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1} ∧
      range e ∪ range e' = (range fun s => c (s, 0)) ∧
      range e ∩ range e' = d '' {p | ‖(p : E2)‖ = 1} := by
  let ι := Complex.orthonormalBasisOneI.repr
  let k : Circle → closedBall (0 : E2) 1 := fun z => ⟨ι z, by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
  have hk : range k = {p : closedBall (0 : E2) 1 | ‖(p : E2)‖ = 1} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact (ι.norm_map _).trans (Circle.norm_coe z)
    · intro hq
      exact ⟨⟨ι.symm q, mem_sphere_zero_iff_norm.2 ((ι.symm.norm_map _).trans hq)⟩,
        Subtype.ext (ι.apply_symm_apply _)⟩
  have hki : Function.Injective k := fun a b h =>
    Subtype.ext (ι.injective (congrArg Subtype.val h))
  have hγC : range (d ∘ k) = d '' {p | ‖(p : E2)‖ = 1} := by rw [range_comp, hk]
  have hcS : IsEmbedding fun s : S2 => c (s, 0) :=
    hc.isEmbedding.comp (IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id)
  obtain ⟨e, e', he, he', heC, he'C, hint, hun⟩ :=
    Canon.exists_discs_of_homeomorph_sphere hcS.toHomeomorph.symm
      (hd.continuous.comp (by fun_prop : Continuous k)) (hd.injective.comp hki) (hγC ▸ hD)
  rw [hγC] at heC he'C hint
  exact ⟨e, e', he, he', heC, he'C, hun, hint.antisymm
    (subset_inter (heC ▸ image_subset_range _ _) (he'C ▸ image_subset_range _ _))⟩

/-- At a point of the common rim either disc of a sphere is one half of the plane of a chart in
which the rim is a line. -/
theorem exists_half_plane {S C : Set X} {e e' : closedBall (0 : E2) 1 → X} (he : IsEmbedding e)
    (he' : IsEmbedding e') (heC : e '' {p | ‖(p : E2)‖ = 1} = C)
    (he'C : e' '' {p | ‖(p : E2)‖ = 1} = C) (hun : range e ∪ range e' = S)
    (hint : range e ∩ range e' = C) {ψ : (ℝ × ℝ) × ℝ → X} (hψ : IsOpenEmbedding ψ)
    (hψS : ∀ v, ψ v ∈ S ↔ v.1.2 = 0) (hside : ∀ v, ψ v ∈ C ↔ v.1.1 = 0 ∧ v.1.2 = 0) :
    (∀ v, ψ v ∈ range e ↔ v.1.2 = 0 ∧ 0 ≤ v.1.1) ∨
      ∀ v, ψ v ∈ range e ↔ v.1.2 = 0 ∧ v.1.1 ≤ 0 := by
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hCe : C ⊆ range e := heC ▸ image_subset_range _ _
  -- the two halves of the plane on the sphere
  have half : ∀ s : Set ℝ, Convex ℝ s → (0 : ℝ) ∉ s →
      ψ '' ((s ×ˢ {0}) ×ˢ univ) ⊆ range e ∧ Disjoint (ψ '' ((s ×ˢ {0}) ×ˢ univ)) (range e') ∨
      ψ '' ((s ×ˢ {0}) ×ˢ univ) ⊆ range e' ∧ Disjoint (ψ '' ((s ×ˢ {0}) ×ˢ univ)) (range e) :=
    fun s hs h0 => NormalSurfaces.subset_or_subset_of_sides
      (((hs.prod (convex_singleton 0)).prod convex_univ).isPreconnected.image ψ
        hψ.continuous.continuousOn)
      (isCompact_range he.continuous).isClosed (isCompact_range he'.continuous).isClosed
      (by rintro _ ⟨v, hv, rfl⟩; exact hun.superset ((hψS v).2 hv.1.2))
      hint.subset
      (disjoint_left.2 (by rintro _ ⟨v, hv, rfl⟩ h; exact h0 (((hside v).1 h).1 ▸ hv.1.1)))
  have hmem : ∀ (s : Set ℝ) (v : (ℝ × ℝ) × ℝ), v.1.1 ∈ s → v.1.2 = 0 →
      ψ v ∈ ψ '' ((s ×ˢ {0}) ×ˢ univ) := fun s v h h' => ⟨v, ⟨⟨h, h'⟩, mem_univ _⟩, rfl⟩
  have near : ∀ {f : closedBall (0 : E2) 1 → X}, IsEmbedding f →
      f '' {p | ‖(p : E2)‖ = 1} = C → range f ⊆ S →
      ∃ v : (ℝ × ℝ) × ℝ, ψ v ∈ range f ∧ v.1.2 = 0 ∧ v.1.1 ≠ 0 := by
    intro f hf hfC hfS
    obtain ⟨z, ⟨v, rfl⟩, hz, hzC⟩ := mem_closure_iff.1 (range_subset_closure_inside hf
      (hfC.superset.trans (image_subset_range _ _) ((hside 0).2 ⟨rfl, rfl⟩))) _
      hψ.isOpen_range (mem_range_self 0)
    have hv2 : v.1.2 = 0 := (hψS v).1 (hfS hz)
    exact ⟨v, hz, hv2, fun h => hzC (hfC.superset ((hside v).2 ⟨h, hv2⟩))⟩
  rcases half (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with ⟨hpe, hpd⟩ | ⟨hpe, hpd⟩ <;>
    rcases half (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ)) with ⟨hne, hnd⟩ | ⟨hne, hnd⟩
  · obtain ⟨v, hv, h2, h1⟩ := near he' he'C (hun ▸ subset_union_right)
    rcases h1.lt_or_gt with h | h
    exacts [absurd hv (disjoint_left.1 hnd (hmem _ v h h2)),
      absurd hv (disjoint_left.1 hpd (hmem _ v h h2))]
  · refine Or.inl fun v => ⟨fun h => ⟨(hψS v).1 (hun.subset (Or.inl h)), not_lt.1 fun h1 => ?_⟩,
      fun h => ?_⟩
    · exact disjoint_left.1 hnd (hmem _ v h1 ((hψS v).1 (hun.subset (Or.inl h)))) h
    · rcases h.2.lt_or_eq with h' | h'
      exacts [hpe (hmem _ v h' h.1), hCe ((hside v).2 ⟨h'.symm, h.1⟩)]
  · refine Or.inr fun v => ⟨fun h => ⟨(hψS v).1 (hun.subset (Or.inl h)), not_lt.1 fun h1 => ?_⟩,
      fun h => ?_⟩
    · exact disjoint_left.1 hpd (hmem _ v h1 ((hψS v).1 (hun.subset (Or.inl h)))) h
    · rcases h.2.lt_or_eq with h' | h'
      exacts [hne (hmem _ v h' h.1), hCe ((hside v).2 ⟨h', h.1⟩)]
  · obtain ⟨v, hv, h2, h1⟩ := near he heC (hun ▸ subset_union_left)
    rcases h1.lt_or_gt with h | h
    exacts [absurd hv (disjoint_left.1 hnd (hmem _ v h h2)),
      absurd hv (disjoint_left.1 hpd (hmem _ v h h2))]

/-- At a point of the rim the disc and either side make a flat surface. -/
private theorem flat_rim {S C : Set X} {d e e' : closedBall (0 : E2) 1 → X} (he : IsEmbedding e)
    (he' : IsEmbedding e') (heC : e '' {p | ‖(p : E2)‖ = 1} = C)
    (he'C : e' '' {p | ‖(p : E2)‖ = 1} = C) (hun : range e ∪ range e' = S)
    (hint : range e ∩ range e' = C) (hD : range d ∩ S = C) {ψ : (ℝ × ℝ) × ℝ → X}
    (hψ : IsOpenEmbedding ψ) (hψS : ∀ v, ψ v ∈ S ↔ v.1.2 = 0)
    (hψD : ∀ v, ψ v ∈ range d ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) :
    ∃ φ : E3 → X, IsOpenEmbedding φ ∧ ψ 0 ∈ range φ ∧
      φ ⁻¹' (range d ∪ range e) = {x | x 2 = 0} := by
  have hside : ∀ v : (ℝ × ℝ) × ℝ, ψ v ∈ C ↔ v.1.1 = 0 ∧ v.1.2 = 0 := fun v => by
    rw [show ψ v ∈ C ↔ ψ v ∈ range d ∩ S from Set.ext_iff.1 hD.symm _, mem_inter_iff, hψD, hψS]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2⟩⟩
  rcases exists_half_plane he he' heC he'C hun hint hψ hψS hside with h | h
  · exact flat_union hψ hψD h
  · let neg : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).prodCongr (Homeomorph.refl ℝ)
    have h' := flat_union (ψ := ψ ∘ neg) (hψ.comp neg.isOpenEmbedding)
      (fun v => (hψD _).trans (by simp [neg])) fun v => (h _).trans (by simp [neg])
    rwa [Function.comp_apply, show neg 0 = 0 from by simp [neg, Prod.ext_iff]] at h'

/-- **Surgery along a transverse disc.** -/
theorem exists_surgery {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hbad : ¬ BoundsBall (range fun s => c (s, 0))) {d : closedBall (0 : E2) 1 → X}
    (hd : IsEmbedding d)
    (hD : range d ∩ (range fun s => c (s, 0)) = d '' {p | ‖(p : E2)‖ = 1})
    (hinner : ∀ p ∈ range d, p ∉ d '' {p | ‖(p : E2)‖ = 1} → ∃ ψ : (ℝ × ℝ) × ℝ → X,
      IsOpenEmbedding ψ ∧ ψ 0 = p ∧ ∀ v, ψ v ∈ range d ↔ v.1.2 = 0)
    (hrim : ∀ p ∈ d '' {p | ‖(p : E2)‖ = 1}, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧
      ψ 0 = p ∧ (∀ v, ψ v ∈ range (fun s => c (s, 0)) ↔ v.1.2 = 0) ∧
        ∀ v, ψ v ∈ range d ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) :
    ∃ e e' : closedBall (0 : E2) 1 → X, IsEmbedding e ∧ IsEmbedding e' ∧
      range e ∪ range e' = (range fun s => c (s, 0)) ∧
      range e ∩ range e' = d '' {p | ‖(p : E2)‖ = 1} ∧
      e '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1} ∧
      e' '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1} ∧
      ∃ c' : S2 × ℝ → X, IsOpenEmbedding c' ∧
        (range fun s => c' (s, 0)) = range d ∪ range e ∧
        ¬ BoundsBall (range fun s => c' (s, 0)) := by
  set C := d '' {p | ‖(p : E2)‖ = 1}
  set S := range fun s => c (s, 0)
  obtain ⟨e, e', he, he', heC, he'C, hun, hint'⟩ := exists_sides hc hd (hD.superset.trans inter_subset_right)
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- each of the two spheres is flat
  have flat : ∀ {e e' : closedBall (0 : E2) 1 → X}, IsEmbedding e → IsEmbedding e' →
      e '' {p | ‖(p : E2)‖ = 1} = C → e' '' {p | ‖(p : E2)‖ = 1} = C →
      range e ∪ range e' = S → range e ∩ range e' = C → ∀ p ∈ range d ∪ range e,
        ∃ φ : E3 → X, IsOpenEmbedding φ ∧ p ∈ range φ ∧
          φ ⁻¹' (range d ∪ range e) = {x | x 2 = 0} := by
    intro e e' he he' heC he'C hun hint p hp
    by_cases hpC : p ∈ C
    · obtain ⟨ψ, hψ, rfl, hψS, hψD⟩ := hrim p hpC
      exact flat_rim he he' heC he'C hun hint hD hψ hψS hψD
    rcases hp with hp | hp
    · -- inside the disc
      obtain ⟨ψ, hψ, rfl, hψD⟩ := hinner p hp hpC
      have hU : IsOpen (ψ ⁻¹' Sᶜ) := by
        refine IsOpen.preimage hψ.continuous (isOpen_compl_iff.2 ?_)
        rw [← hun]
        exact (isCompact_range he.continuous).isClosed.union
          (isCompact_range he'.continuous).isClosed
      obtain ⟨σ, hσ, hmono, hσ0, hin⟩ := exists_shrink hU fun h => hpC (hD.subset ⟨hp, h⟩)
      have h := exists_flat_chart (S := range d ∪ range e)
        (hψ.comp ((hσ.prodMap hσ).prodMap hσ)) (Homeomorph.refl _) fun v => ?_
      · simpa [hσ0, Prod.map, Prod.mk_zero_zero] using h
      simp only [Function.comp_apply, mem_union, hψD, Prod.map, Homeomorph.refl_apply, id]
      exact ⟨fun h => hmono.injective ((h.resolve_right fun hv =>
        hin v (hun.subset (Or.inl hv))).trans hσ0.symm), fun h => Or.inl (by rw [h, hσ0])⟩
    · -- inside the disc of the sphere
      obtain ⟨x, rfl⟩ := hun.subset (Or.inl hp)
      refine exists_flat_chart_of_bicollar hc x
        ((isCompact_range hd.continuous).isClosed.union
          (isCompact_range he'.continuous).isClosed).isOpen_compl ?_ ?_
      · rintro (h | h)
        · exact hpC (hD.subset ⟨h, mem_range_self x⟩)
        · exact hpC (hint.subset ⟨hp, h⟩)
      · change (range d ∪ range e) ∩ _ = S ∩ _
        rw [← hun]
        ext q
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
  have bicollar : ∀ {e e' : closedBall (0 : E2) 1 → X}, IsEmbedding e → IsEmbedding e' →
      e '' {p | ‖(p : E2)‖ = 1} = C → e' '' {p | ‖(p : E2)‖ = 1} = C →
      range e ∪ range e' = S → range e ∩ range e' = C →
      ∃ c' : S2 × ℝ → X, IsOpenEmbedding c' ∧
        (range fun s => c' (s, 0)) = range d ∪ range e := by
    intro e e' he he' heC he'C hun hint
    have hde : range d ∩ range e ⊆ d '' {p | ‖(p : E2)‖ = 1} := fun q hq =>
      hD.subset ⟨hq.1, hun.subset (Or.inl hq.2)⟩
    obtain ⟨h⟩ := Canon.nonempty_homeomorph_sphere_of_discs hd he heC.symm hde
    exact exists_bicollar_of_flat h (flat he he' heC he'C hun hint)
  obtain ⟨c₁, hc₁, h₁⟩ := bicollar he he' heC he'C hun hint'
  obtain ⟨c₂, hc₂, h₂⟩ := bicollar he' he he'C heC ((union_comm _ _).trans hun)
    ((inter_comm _ _).trans hint')
  by_cases hb₁ : BoundsBall (range fun s => c₁ (s, 0))
  · by_cases hb₂ : BoundsBall (range fun s => c₂ (s, 0))
    · exact absurd (boundsBall_of_disc hc hc₁ hc₂ hd he he' heC he'C hun hint' hD h₁ h₂ hb₁ hb₂)
        hbad
    · exact ⟨e', e, he', he, (union_comm _ _).trans hun, (inter_comm _ _).trans hint',
        he'C, heC, c₂, hc₂, h₂, hb₂⟩
  · exact ⟨e, e', he, he', hun, hint', heC, he'C, c₁, hc₁, h₁, hb₁⟩

end EquivariantSphere

/-
The translations over a covering.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Region
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone
import Canon.Lemmas.Manifold3.EquivariantSphere.DeckInvolution
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.EquivariantSphere.Translate

/-!
# The translations over a covering

Let a polyhedron be homeomorphic to a covering space.  Its translations which commute with the
projection form a group acting freely, without involutions when the fundamental group below has
none, and transitive on the fibres when they realise every deck transformation.

## Main definitions

* `EquivariantSphere.deckTranslations`: the group.

## Main results

* `EquivariantSphere.translate_ne_of_mem_deckTranslations`,
  `EquivariantSphere.eq_one_of_mul_self_deckTranslations`,
  `EquivariantSphere.exists_mem_deckTranslations`: it is free, torsion of order two is absent,
  it is transitive on fibres.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)}

/-- A translation keeps the polyhedron. -/
theorem translate_mem_polyhedron {f : Equiv.Perm V} (hf : ∀ s ∈ T, f.finsetCongr s ∈ T)
    {w : V → ℝ} (hw : w ∈ polyhedron T) : translate f w ∈ polyhedron T := by
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  exact mem_biUnion (hf s hs) (translate_mem_cell_iff.2 hws)

/-- A moved point is the point read along the inverse bijection. -/
theorem translate_eq_comp (f : Equiv.Perm V) (w : V → ℝ) : translate f w = w ∘ f.symm := by
  funext v
  obtain ⟨u, rfl⟩ := f.surjective v
  simp [translate_apply_apply]

variable [LinearOrder V] {M X : Type*} [TopologicalSpace X] (h : polyhedron T ≃ₜ X) (p : X → M)

/-- The translations which commute with the projection. -/
def deckTranslations : Subgroup (Equiv.Perm V) where
  carrier := {f | IsTranslation T f ∧ ∀ w (hw : translate f w.1 ∈ polyhedron T),
    p (h ⟨translate f w.1, hw⟩) = p (h w)}
  one_mem' := ⟨⟨fun s => by simp [Equiv.Perm.one_def],
      fun _ _ => strictMonoOn_id⟩, fun w hw => by simp [translate_one]⟩
  mul_mem' := fun {f g} hf hg => by
    refine ⟨⟨fun s => ?_, fun s hs => ?_⟩, fun w hw => ?_⟩
    · rw [show (f * g).finsetCongr s = f.finsetCongr (g.finsetCongr s) by
        simp only [Equiv.finsetCongr_apply, Finset.map_map]; rfl, hf.1.mem_iff, hg.1.mem_iff]
    · exact (hf.1.mono _ ((hg.1.mem_iff s).2 hs)).comp (hg.1.mono s hs) fun v hv =>
        Finset.mem_coe.2 ((apply_mem_finsetCongr g).2 hv)
    · have hw' := translate_mem_polyhedron (fun s hs => (hg.1.mem_iff s).2 hs) w.2
      refine (congrArg (fun z => p (h z)) (Subtype.ext translate_mul)).trans
        ((hf.2 ⟨_, hw'⟩ ?_).trans (hg.2 w hw'))
      exact translate_mul (g := f) (f := g) ▸ hw
  inv_mem' := fun {f} hf => by
    have hmem : ∀ s, f⁻¹.finsetCongr s ∈ T ↔ s ∈ T := fun s => by
      rw [← hf.1.mem_iff (f⁻¹.finsetCongr s), Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
        Finset.map_map]
      refine iff_of_eq (congrArg (· ∈ T) ?_)
      ext v
      simp
    refine ⟨⟨hmem, fun s hs a ha b hb hab => ?_⟩, fun w hw => ?_⟩
    · by_contra hle
      have hm := (hf.1.mono _ ((hmem s).2 hs)).monotoneOn
        (Finset.mem_coe.2 ((apply_mem_finsetCongr f⁻¹).2 (Finset.mem_coe.1 hb)))
        (Finset.mem_coe.2 ((apply_mem_finsetCongr f⁻¹).2 (Finset.mem_coe.1 ha))) (not_lt.1 hle)
      rw [Equiv.Perm.inv_def, f.apply_symm_apply, f.apply_symm_apply] at hm
      exact absurd hm (not_le.2 hab)
    · have he : translate f (translate f⁻¹ w.1) = w.1 := by
        rw [← translate_mul, mul_inv_cancel, translate_one]
      rw [← hf.2 ⟨_, hw⟩ (he.symm ▸ w.2)]
      exact congrArg (fun z => p (h z)) (Subtype.ext he)

variable {h p}

/-- A translation of the group keeps `T`. -/
theorem finsetCongr_mem_of_mem_deckTranslations {f : Equiv.Perm V}
    (hf : f ∈ deckTranslations h p) {s : Finset V} (hs : s ∈ T) : f.finsetCongr s ∈ T :=
  (hf.1.mem_iff s).2 hs

/-- A translation of the group acts on the covering space over the base. -/
theorem exists_deck_of_mem_deckTranslations {f : Equiv.Perm V} (hf : f ∈ deckTranslations h p) :
    ∃ σ : C(X, X), (∀ e, p (σ e) = p e) ∧
      ∀ w : polyhedron T, (h.symm (σ (h w)) : V → ℝ) = translate f w := by
  have hmem : ∀ e, translate f (h.symm e).1 ∈ polyhedron T := fun e =>
    translate_mem_polyhedron (fun s hs => (hf.1.mem_iff s).2 hs) (h.symm e).2
  refine ⟨⟨fun e => h ⟨_, hmem e⟩, h.continuous.comp (((translate f).continuous.comp
    (continuous_subtype_val.comp h.symm.continuous)).subtype_mk _)⟩, fun e => ?_, fun w => ?_⟩
  · show p (h ⟨translate f (h.symm e).1, hmem e⟩) = _
    rw [hf.2, h.apply_symm_apply]
  · show (h.symm (h ⟨translate f (h.symm (h w)).1, hmem _⟩)).1 = _
    simp

variable [TopologicalSpace M] (hp : IsCoveringMap p) (hv : ∀ v, ∃ s ∈ T, v ∈ s)
include hp hv

/-- A nontrivial translation of the group moves every point. -/
theorem translate_ne_of_mem_deckTranslations [PreconnectedSpace X] {f : Equiv.Perm V}
    (hf : f ∈ deckTranslations h p) (hne : f ≠ 1) {w : V → ℝ} (hw : w ∈ polyhedron T) :
    translate f w ≠ w := by
  intro hfix
  obtain ⟨σ, hσp, hσ⟩ := exists_deck_of_mem_deckTranslations hf
  have hid : ⇑σ = id := hp.eq_of_comp_eq σ.continuous continuous_id (funext hσp) (h ⟨w, hw⟩)
    (h.symm.injective (Subtype.ext ((hσ ⟨w, hw⟩).trans (hfix.trans
      (congrArg Subtype.val (h.symm_apply_apply ⟨w, hw⟩)).symm))))
  refine hne (Equiv.ext fun v => ?_)
  obtain ⟨s, hs, hvs⟩ := hv v
  have hc : centre {v} ∈ polyhedron T := mem_biUnion hs
    (cell_mono (Finset.singleton_subset_iff.2 hvs) (centre_mem_cell (Finset.singleton_nonempty v)))
  have h1 := hσ ⟨_, hc⟩
  rw [hid, id, h.symm_apply_apply, translate_centre] at h1
  have h2 := congrFun h1 v
  by_contra hv'
  rw [Equiv.Perm.one_apply] at hv'
  simp [centre, Equiv.finsetCongr_apply, Ne.symm hv'] at h2

/-- Without elements of order two below, the group has no involutions. -/
theorem eq_one_of_mul_self_deckTranslations [SimplyConnectedSpace X]
    (h2 : ∀ (x : M) (a : FundamentalGroup M x), a * a = 1 → a = 1) {f : Equiv.Perm V}
    (hf : f ∈ deckTranslations h p) (hff : f * f = 1) : f = 1 := by
  by_contra hne
  obtain ⟨σ, hσp, hσ⟩ := exists_deck_of_mem_deckTranslations hf
  obtain ⟨e₀⟩ : Nonempty X := inferInstance
  have hσσ : ∀ e, σ (σ e) = e := fun e => h.symm.injective (Subtype.ext (by
    have h1 := hσ (h.symm (σ e))
    have h0 := hσ (h.symm e)
    rw [h.apply_symm_apply] at h1 h0
    rw [h1, h0, ← translate_mul, hff, translate_one]))
  refine translate_ne_of_mem_deckTranslations hp hv hf hne (h.symm e₀).2 ?_
  rw [← hσ, h.apply_symm_apply, apply_eq_of_deck_involution hp hσp hσσ e₀ (h2 _)]

omit hv in
/-- The group is transitive on the fibres when it realises all deck transformations. -/
theorem exists_mem_deckTranslations [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hdeck : ∀ g : X ≃ₜ X, p ∘ g = p → ∃ f, IsTranslation T f ∧
      ∀ w : polyhedron T, ∃ hw : w.1 ∘ f.symm ∈ polyhedron T, h ⟨_, hw⟩ = g (h w))
    {a b : polyhedron T} (hab : p (h a) = p (h b)) :
    ∃ f ∈ deckTranslations h p, translate f a.1 = b.1 := by
  obtain ⟨g, hgp, hga⟩ := hp.exists_homeomorph_of_simplyConnected hp (h a) (h b) hab
  obtain ⟨f, hf, hfg⟩ := hdeck g hgp
  refine ⟨f, ⟨hf, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨hw', he⟩ := hfg w
    rw [show (⟨translate f w.1, hw⟩ : polyhedron T) = ⟨_, hw'⟩ from
      Subtype.ext (translate_eq_comp f w.1), he]
    exact congrFun hgp (h w)
  · obtain ⟨hw', he⟩ := hfg a
    rw [translate_eq_comp]
    exact congrArg Subtype.val (h.injective (he.trans hga))

end EquivariantSphere

end

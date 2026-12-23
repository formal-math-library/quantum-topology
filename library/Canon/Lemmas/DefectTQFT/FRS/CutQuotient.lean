/-
World sheets cut along intervals and circles as quotients.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Cut world sheets as quotients

A world sheet cut along an interval or a circle is given by the maps of its pieces. It is the
quotient of the disjoint union of the pieces by the identifications along the collar, as the source
defines it.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_homeomorph_quot`
* `DefectTQFT.FRS.CircleCut.exists_homeomorph_quot`
-/

open CategoryTheory RibbonGraphB Set Function Filter Topology
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.FlatDisc
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A space covered by open pieces is the quotient of their disjoint union by the overlaps. -/
theorem exists_homeomorph_quot_pieces {X P Y : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace Y] {A : Set X} {D : Bool → Set P} {f : P → X} {σ : Bool → P → Prop}
    {rest : X → Y} {cap : Bool → P → Y} (hrest : ∀ x ∈ A, map rest (𝓝[A] x) = 𝓝 (rest x))
    (hcap : ∀ b, ∀ p ∈ D b, map (cap b) (𝓝[D b] p) = 𝓝 (cap b p)) (hri : InjOn rest A)
    (hci : ∀ b c p q, p ∈ D b → q ∈ D c → cap b p = cap c q → b = c ∧ p = q)
    (hov : ∀ x ∈ A, ∀ b, ∀ p ∈ D b, rest x = cap b p ↔ σ b p ∧ x = f p)
    (hcov : ∀ y, (∃ x ∈ A, rest x = y) ∨ ∃ b, ∃ p ∈ D b, cap b p = y) :
    ∃ Φ : Quot (fun (x y : A ⊕ Σ b, D b) => ∃ b p h h', σ b p ∧ x = Sum.inl ⟨f p, h⟩ ∧
        y = Sum.inr ⟨b, p, h'⟩) ≃ₜ Y,
      (∀ x h, Φ (Quot.mk _ (Sum.inl ⟨x, h⟩)) = rest x) ∧
        ∀ b p h, Φ (Quot.mk _ (Sum.inr ⟨b, p, h⟩)) = cap b p := by
  let q : A ⊕ (Σ b, D b) → Y := Sum.elim (fun x => rest x) fun z => cap z.1 z.2
  have hq : ∀ a, map q (𝓝 a) = 𝓝 (q a) := by
    rintro (⟨x, hx⟩ | ⟨b, p, hp⟩)
    · rw [nhds_inl, map_map]
      show map (rest ∘ Subtype.val) _ = 𝓝 (rest x)
      rw [← map_map, map_nhds_subtype_val, hrest x hx]
    · rw [nhds_inr, map_map, Sigma.nhds_mk, map_map]
      show map (cap b ∘ Subtype.val) _ = 𝓝 (cap b p)
      rw [← map_map, map_nhds_subtype_val, hcap b p hp]
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun a => (hq a).le
  have hqo : IsOpenMap q := isOpenMap_iff_nhds_le.2 fun a => (hq a).ge
  have hr : ∀ x y : A ⊕ Σ b, D b, (∃ b p h h', σ b p ∧ x = Sum.inl ⟨f p, h⟩ ∧
      y = Sum.inr ⟨b, p, h'⟩) → q x = q y := by
    rintro _ _ ⟨b, p, h, h', hσ, rfl, rfl⟩
    exact (hov _ h b p h').2 ⟨hσ, rfl⟩
  have hbij : Bijective (Quot.lift q hr) := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨⟨x, hx⟩ | ⟨b, p, hp⟩⟩ ⟨⟨x', hx'⟩ | ⟨b', p', hp'⟩⟩ h
      · obtain rfl := hri hx hx' h
        rfl
      · obtain ⟨hσ, rfl⟩ := (hov x hx b' p' hp').1 h
        exact Quot.sound ⟨b', p', hx, hp', hσ, rfl, rfl⟩
      · obtain ⟨hσ, rfl⟩ := (hov x' hx' b p hp).1 h.symm
        exact (Quot.sound ⟨b, p, hx', hp, hσ, rfl, rfl⟩).symm
      · obtain ⟨rfl, rfl⟩ := hci b b' p p' hp hp' h
        rfl
    · rcases hcov y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
      exacts [⟨Quot.mk _ (Sum.inl ⟨x, hx⟩), rfl⟩, ⟨Quot.mk _ (Sum.inr ⟨b, p, hp⟩), rfl⟩]
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen (continuous_quot_lift hr hqc)
    (fun V hV => by
      rw [← image_preimage_eq V Quot.mk_surjective, ← image_comp]
      exact hqo _ (hV.preimage continuous_quot_mk)),
    fun _ _ => rfl, fun _ _ _ => rfl⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}

/-- **A world sheet cut along an interval is the quotient of the source**: the rest of the sheet and
the two half-discs, with `f p` identified with `p` where `p` is in the half of the strip beyond the
chord. -/
theorem IntervalCut.exists_homeomorph_quot {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') :
    ∃ Φ : Quot (fun (x y : ((f '' chord)ᶜ : Set X.carrier) ⊕ Σ b, discCap ε b) =>
        ∃ b p h h', side b * p.2 < 0 ∧ x = Sum.inl ⟨f p, h⟩ ∧ y = Sum.inr ⟨b, p, h'⟩) ≃ₜ
        Y.sheet.carrier,
      (∀ x h, Φ (Quot.mk _ (Sum.inl ⟨x, h⟩)) = Y.rest x) ∧
        ∀ b p h, Φ (Quot.mk _ (Sum.inr ⟨b, p, h⟩)) = Y.cap b p := by
  refine exists_homeomorph_quot_pieces (f := f) (σ := fun b p => side b * p.2 < 0) (fun x hx => ?_)
    (fun b p hp => ?_) Y.rest_injOn Y.cap_injective Y.overlap Y.cover
  · rw [Y.collar.isClosed_interval.isOpen_compl.nhdsWithin_eq hx]
    exact (Y.isLocalDiffeomorphAt_rest Y.collar hx).map_nhds_eq'
  · refine le_antisymm ((Y.cap_smooth b).continuousOn p hp) ?_
    have h1 := (Y.isLocalDiffeomorphAt_cap b hp).map_nhds_eq'
    rw [Function.comp_apply, flatCoord_flatPt hp.1, ← map_map] at h1
    rw [← h1]
    refine map_mono ?_
    have h2 := contMDiff_flatCoord.continuous.tendsto (flatPt p)
    rw [flatCoord_flatPt hp.1] at h2
    exact tendsto_nhdsWithin_iff.2 ⟨h2, eventually_mem_discCap b hp⟩

/-- **A world sheet cut along a circle is the quotient of the source**: the rest of the sheet and
the two caps of the sphere, with `f p` identified with `p` where `p` is in the half of the annulus
beyond the equator. -/
theorem CircleCut.exists_homeomorph_quot {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} (Y : CircleCut X f ε i j i' j' φ φ') :
    ∃ Φ : Quot (fun (x y : ((f '' equator)ᶜ : Set X.carrier) ⊕ Σ b, sphereCap ε b) =>
        ∃ b p h h', side b * p.2.2 < 0 ∧ x = Sum.inl ⟨f p, h⟩ ∧ y = Sum.inr ⟨b, p, h'⟩) ≃ₜ
        Y.sheet.carrier,
      (∀ x h, Φ (Quot.mk _ (Sum.inl ⟨x, h⟩)) = Y.rest x) ∧
        ∀ b p h, Φ (Quot.mk _ (Sum.inr ⟨b, p, h⟩)) = Y.cap b p := by
  refine exists_homeomorph_quot_pieces (f := f) (σ := fun b p => side b * p.2.2 < 0)
    (fun x hx => ?_) (fun b p hp => ?_) Y.rest_injOn Y.cap_injective Y.overlap Y.cover
  · rw [Y.collar.isClosed_circle.isOpen_compl.nhdsWithin_eq hx]
    exact (Y.isLocalDiffeomorphAt_rest Y.collar hx).map_nhds_eq'
  · obtain ⟨O, hO, hOs, hs⟩ := Y.cap_smooth b
    refine le_antisymm ((hs.continuousOn.mono hOs) p hp) ?_
    have h1 := (Y.isLocalDiffeomorphAt_cap b hp).map_nhds_eq'
    rw [Function.comp_apply, spacePoint_ofSpace hp.1, ← map_map] at h1
    rw [← h1]
    refine map_mono ?_
    have h2 := contMDiff_spacePoint.continuous.tendsto (ofSpace p)
    rw [spacePoint_ofSpace hp.1] at h2
    exact tendsto_nhdsWithin_iff.2 ⟨h2, CircleCut.eventually_mem_sphereCap b hp⟩

end DefectTQFT.FRS

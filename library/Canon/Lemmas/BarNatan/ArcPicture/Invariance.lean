/-
Isotopic pictures have the same records.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Marks
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.Jordan.ArcEnds

/-!
# Isotopic pictures have the same records

A picture has one record, up to the numbering of its closed arcs and of its regions, and an isotopy
of pictures keeps the records.

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_isRenaming`, `BarNatan.ArcPicture.IsRecord.iso`: two
  records of one picture.
* `BarNatan.ArcPicture.IsNumbering.of_isRenaming`, `BarNatan.ArcPicture.IsRecord.of_iso`: a
  renumbered record.
* `BarNatan.ArcPicture.IsIsotopy.isNumbering`, `BarNatan.ArcPicture.Isotopic.isRecord`: records are
  kept by isotopies.
-/

open Set Metric Topology Homeomorph
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

section Arcs

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}

/-- An arc is known by one of its ends. -/
theorem partner_unique {A A' : Set ℂ} {x y y' : ArcEnd ι ks k} (hA : A ∈ P.arcs) (hA' : A' ∈ P.arcs)
    (h : Jordan.IsArc A (P.mark x) (P.mark y)) (h' : Jordan.IsArc A' (P.mark x) (P.mark y')) :
    y = y' := by
  obtain rfl : A = A' := P.disjoint_arcs.elim_set hA hA' _ h.left_mem h'.left_mem
  refine P.mark_injective ((h.right_eq_or h').resolve_left h.ne.symm)

theorem eq_of_mem_regions {R R' : Set ℂ} {z : ℂ} (hR : R ∈ P.regions) (hR' : R' ∈ P.regions)
    (h : z ∈ R) (h' : z ∈ R') : R = R' := by
  obtain ⟨a, -, rfl⟩ := hR
  obtain ⟨b, -, rfl⟩ := hR'
  rw [connectedComponentIn_eq h, connectedComponentIn_eq h']

end Arcs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}
  {c c' : PlanarArcCode ι ks k}

variable {L : Fin c.toArcDiagram.loops → Set ℂ} {R : Fin c.regions → Set ℂ}
  {L' : Fin c'.toArcDiagram.loops → Set ℂ} {R' : Fin c'.regions → Set ℂ}

/-- Two records of one picture differ by the numbering of the closed arcs and of the regions. -/
theorem IsNumbering.exists_isRenaming (h : P.IsNumbering c L R) (h' : P.IsNumbering c' L' R') :
    ∃ eL eR, c.IsRenaming c' eL eR ∧ (∀ l, L' (eL l) = L l) ∧ ∀ r, R' (eR r) = R r := by
  have key : ∀ {m n : ℕ} {f : Fin m → Set ℂ} {g : Fin n → Set ℂ} {S : Set (Set ℂ)},
      BijOn f univ S → BijOn g univ S → ∃ e : Fin m ≃ Fin n, ∀ i, g (e i) = f i :=
    fun {m n f g S} hf hg => by
      choose e he using fun i => hg.surjOn (hf.mapsTo (mem_univ i))
      choose e' he' using fun i => hf.surjOn (hg.mapsTo (mem_univ i))
      exact ⟨⟨e, e', fun i => hf.injOn (mem_univ _) (mem_univ _) (by rw [(he' _).2, (he i).2]),
        fun i => hg.injOn (mem_univ _) (mem_univ _) (by rw [(he _).2, (he' i).2])⟩,
        fun i => (he i).2⟩
  obtain ⟨eL, hL⟩ := key h.closed_arcs h'.closed_arcs
  obtain ⟨eR, hR⟩ := key h.regions h'.regions
  have hreg : ∀ {r r' z}, z ∈ R r → z ∈ R' r' → r' = eR r := fun {r r' z} hz hz' =>
    h'.regions.injOn (mem_univ _) (mem_univ _) ((eq_of_mem_regions
      (h'.regions.mapsTo (mem_univ _)) (h.regions.mapsTo (mem_univ _)) hz' hz).trans (hR r).symm)
  refine ⟨eL, eR, ⟨fun x => ?_, fun x => ?_, fun i => hreg (h.base i) (h'.base i), fun l => ?_⟩,
    hL, hR⟩
  · obtain ⟨A, hA, h₁⟩ := h.pair x
    obtain ⟨A', hA', h₂⟩ := h'.pair x
    exact partner_unique hA' hA h₂ h₁
  · rcases x with q | y
    · obtain ⟨θ, h₁, h₂⟩ := ((h.region_outer q).and (h'.region_outer q)).exists
      exact hreg h₁ h₂
    · obtain ⟨θ, h₁, h₂⟩ := ((h.region_hole y).and (h'.region_hole y)).exists
      exact hreg h₁ h₂
  · refine Sym2.ext fun r => ?_
    obtain ⟨r, rfl⟩ := eR.surjective r
    rw [h'.sides, hL, hR, ← h.sides, Sym2.mem_map]
    exact ⟨fun hr => ⟨r, hr, rfl⟩, fun ⟨r', hr', e⟩ => eR.injective e ▸ hr'⟩

/-- A renumbered record of a picture is a record of the picture. -/
theorem IsNumbering.of_isRenaming (h : P.IsNumbering c L R)
    {eL : Fin c.toArcDiagram.loops ≃ Fin c'.toArcDiagram.loops}
    {eR : Fin c.regions ≃ Fin c'.regions} (hc : c.IsRenaming c' eL eR) :
    P.IsNumbering c' (L ∘ eL.symm) (R ∘ eR.symm) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  have hb : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) {f : Fin m → Set ℂ} {S : Set (Set ℂ)},
      BijOn f univ S → BijOn (f ∘ e.symm) univ S := fun {_ _} e {_ _} hf =>
    hf.comp (bijOn_univ.2 e.symm.bijective)
  refine ⟨fun x => ?_, hb eL h.closed_arcs, hb eR h.regions, fun q => ?_, fun y => ?_, fun i => ?_,
    fun l r => ?_⟩
  · rw [h₁]
    exact h.pair x
  · rw [h₂, Function.comp_apply, eR.symm_apply_apply]
    exact h.region_outer q
  · rw [h₂, Function.comp_apply, eR.symm_apply_apply]
    exact h.region_hole y
  · rw [h₃, Function.comp_apply, eR.symm_apply_apply]
    exact h.base i
  · obtain ⟨l, rfl⟩ := eL.surjective l
    obtain ⟨r, rfl⟩ := eR.surjective r
    rw [h₄, Sym2.mem_map, Function.comp_apply, Function.comp_apply, eL.symm_apply_apply,
      eR.symm_apply_apply, ← h.sides]
    exact ⟨fun ⟨r', hr', e⟩ => eR.injective e ▸ hr', fun hr => ⟨r, hr, rfl⟩⟩

/-- The end of an isotopy of pictures carries a numbering of the closed arcs and of the regions of
one picture to one of the other. -/
theorem IsIsotopy.isNumbering {f : ℂ ≃ₜ ℂ} (hf : P.IsIsotopy P' f) (h : P.IsNumbering c L R) :
    P'.IsNumbering c (fun l => f '' L l) fun r => f '' R r := by
  have ha := hf.2.2.2.2
  have hU : f '' (P.surface \ ⋃₀ P.arcs) = P'.surface \ ⋃₀ P'.arcs := by
    rw [image_sdiff f.injective, hf.image_surface, image_sUnion, ha]
  have hinj : Function.Injective fun A : Set ℂ => f '' A := f.injective.image_injective
  have hside : ∀ {a : ℝ} {s s' : Set ℝ} {b : Option ι} {r} {g : ℝ ≃o ℝ}, g '' s = s' →
      (∀ θ, f (P.point b θ) = P'.point b (g θ)) → (∀ᶠ θ in 𝓝[s] a, P.point b θ ∈ R r) →
      ∀ᶠ θ in 𝓝[s'] g a, P'.point b θ ∈ f '' R r := fun {a s s' b r g} hss hgf hθ => by
    have h₁ : Filter.map g (𝓝[s] a) = 𝓝[g '' s] g a :=
      g.toHomeomorph.isEmbedding.map_nhdsWithin_eq s a
    rw [← hss, ← h₁, Filter.eventually_map]
    refine hθ.mono fun θ h₁ => ?_
    exact (hgf θ) ▸ mem_image_of_mem f h₁
  refine ⟨fun x => ?_, ?_, ?_, fun q => ?_, fun y => ?_, fun i => ?_, fun l r => ?_⟩
  · obtain ⟨A, hA, h₁⟩ := h.pair x
    refine ⟨f '' A, ha ▸ mem_image_of_mem _ hA, ?_⟩
    rw [← hf.map_mark, ← hf.map_mark]
    exact h₁.image f.continuous.continuousOn f.injective.injOn
  · refine BijOn.comp (g := (f '' ·)) (t := {A ∈ P.arcs | Jordan.IsJordanCurve A})
      ⟨fun A hA => ?_, hinj.injOn, fun A hA => ?_⟩ h.closed_arcs
    · exact ⟨ha ▸ mem_image_of_mem _ hA.1, hA.2.image f⟩
    · obtain ⟨h₁, h₂⟩ := hA
      rw [← ha] at h₁
      obtain ⟨A, hA, rfl⟩ := h₁
      refine ⟨A, ⟨hA, ?_⟩, rfl⟩
      have h₃ := h₂.image f.symm
      rwa [f.image_symm, f.preimage_image] at h₃
  · refine BijOn.comp (g := (f '' ·)) (t := P.regions) ⟨?_, hinj.injOn, ?_⟩ h.regions
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨f z, hU ▸ mem_image_of_mem f hz, hU ▸ f.image_connectedComponentIn hz⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hU] at hw ⊢
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨_, ⟨z, hz, rfl⟩, f.image_connectedComponentIn hz⟩
  · obtain ⟨g, -, hgm, hgf⟩ := hf.exists_angle_map none
    rw [show P'.angle (Sum.inl q) = g (P.angle (Sum.inl q)) from (hgm q).symm]
    exact hside (g.image_Ioi _) hgf (h.region_outer q)
  · obtain ⟨g, -, hgm, hgf⟩ := hf.exists_angle_map (some y.1)
    rw [show P'.angle (Sum.inr y) = g (P.angle (Sum.inr y)) from (hgm y.2).symm]
    exact hside (g.image_Iio _) hgf (h.region_hole y)
  · obtain ⟨g, hg₀, -, hgf⟩ := hf.exists_angle_map i
    rw [← hg₀, ← hgf]
    exact mem_image_of_mem f (h.base i)
  · rw [h.sides, ← f.image_closure, ← image_inter f.injective, image_nonempty]

/-- Two records of one picture differ by the numbering of the closed arcs and of the regions. -/
theorem IsRecord.iso (h : P.IsRecord c) (h' : P.IsRecord c') : c.Iso c' := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨L', R', h'⟩ := h'
  obtain ⟨eL, eR, he, -⟩ := h.exists_isRenaming h'
  exact ⟨eL, eR, he⟩

/-- A renumbered record of a picture is a record of the picture. -/
theorem IsRecord.of_iso (h : P.IsRecord c) (hc : c.Iso c') : P.IsRecord c' := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨eL, eR, he⟩ := hc
  exact ⟨_, _, h.of_isRenaming he⟩

/-- An isotopy of pictures keeps the records. -/
theorem Isotopic.isRecord (hP : P.Isotopic P') (h : P.IsRecord c) : P'.IsRecord c := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨L, R, h⟩ := h
  exact ⟨_, _, hf.isNumbering h⟩

end BarNatan.ArcPicture

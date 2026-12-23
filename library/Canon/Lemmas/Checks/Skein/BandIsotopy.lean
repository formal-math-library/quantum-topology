/-
Isotopy through parametrised systems of bands is transitive.
-/
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Isotopy through systems of bands

Framed one-dimensional submanifolds of a thickened surface `F × ℝ` are presented by systems of
bands: embedded annuli for the closed components and embedded rectangles for the arcs, whose ends
lie in a given set `X`.  An isotopy is a smooth family of such presentations which satisfy the
conditions `P` of the links in question.  This file proves, for every reasonable class `P` of
presentations, that two isotopies can be run through one after the other.

The point is that the two isotopies need not fit together: the middle link comes with two
presentations.  The second isotopy is read in the parameters of the end of the first one, and the
annuli are thinned during the first isotopy and widened again during the second.

## Main definitions

* `Checks.BandIsotopy.IsRectChange Ψ`: a change of parameters of the rectangle
  `[0, 1] × [-1, 1]` which maps ends to ends, in either direction.
* `Checks.BandIsotopy.IsEndedSystem J X c a`: disjoint embedded annuli which avoid the set `X` and
  embedded rectangles which meet it exactly in their ends.
* `Checks.BandIsotopy.BandJoined J P L L'`: the sets `L` and `L'` are joined by a smooth family of
  presentations which satisfy `P`.
* `Checks.BandIsotopy.IsStable I X P Q`: the class `P` consists of such systems and is kept by
  thinner annuli and by those changes of parameters which occur in it.

## Main results

* `Checks.BandIsotopy.exists_reparam`: two presentations of one set differ by a renumbering of the
  bands and changes of parameters.
* `Checks.BandIsotopy.IsStable.trans`: **isotopy is transitive**.
* `Checks.BandIsotopy.IsStable.exists_from`: an isotopy can be made to begin with any given
  presentation of its first set.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.BandIsotopy

open Skein HalfPlaneBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-! ### Changes of parameters of the rectangle -/

/-- The map `Ψ` of the plane is a *change of parameters of the rectangle* `[0, 1] × [-1, 1]`: it
is smooth on the rectangle with injective derivative there, maps the rectangle bijectively onto
itself, and maps exactly the points of the two ends `t = 0`, `t = 1` to points of the ends. -/
structure IsRectChange (Ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ Ψ bandRect
  /-- The map is a bijection of the rectangle. -/
  bijOn : BijOn Ψ bandRect bandRect
  /-- The derivative within the rectangle is injective. -/
  injective_fderivWithin : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Ψ bandRect p)
  /-- Exactly the points of the ends are mapped to points of the ends. -/
  end_iff : ∀ p ∈ bandRect, ((Ψ p).1 = 0 ∨ (Ψ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)

/-- The points of the two ends of the rectangle are points of the rectangle. -/
theorem end_mem_bandRect {t s : ℝ} (ht : t = 0 ∨ t = 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((t, s) : ℝ × ℝ) ∈ bandRect := by
  rcases ht with rfl | rfl
  · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩

/-- A change of parameters of the rectangle maps each end into one end. -/
theorem IsRectChange.end_fst {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectChange Ψ) {p q : ℝ × ℝ}
    (hp : p ∈ bandRect) (hq : q ∈ bandRect) (hpq : p.1 = q.1) (ht : p.1 = 0 ∨ p.1 = 1) :
    (Ψ p).1 = (Ψ q).1 := by
  have hc : ContinuousOn (fun s : ℝ => (Ψ (p.1, s)).1) (Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (hΨ.contDiffOn.continuousOn.comp
      (by fun_prop) fun s hs => end_mem_bandRect ht hs)
  have h := eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc hc
    (fun s hs => ?_) hp.2 hq.2
  · have e : (p.1, q.2) = q := Prod.ext hpq rfl
    rw [← e]
    exact h
  · rcases (hΨ.end_iff _ (end_mem_bandRect ht hs)).2 ht with h1 | h1
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simpa using h1⟩

/-- The two ends of the rectangle are mapped to the two ends: points of the ends lie on the same
end exactly when their images do. -/
theorem IsRectChange.fst_eq_iff {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectChange Ψ) {p q : ℝ × ℝ}
    (hp : p ∈ bandRect) (hq : q ∈ bandRect) (hp' : p.1 = 0 ∨ p.1 = 1) (hq' : q.1 = 0 ∨ q.1 = 1) :
    (Ψ p).1 = (Ψ q).1 ↔ p.1 = q.1 := by
  refine ⟨fun h => ?_, fun h => hΨ.end_fst hp hq h hp'⟩
  by_contra hne
  -- otherwise the end which `Ψ p` does not belong to is not covered
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hΨp := (hΨ.end_iff p hp).2 hp'
  have h1 : 1 - (Ψ p).1 = 0 ∨ 1 - (Ψ p).1 = 1 := by
    rcases hΨp with e | e <;> simp [e]
  obtain ⟨r, hr, hre⟩ := hΨ.bijOn.surjOn (end_mem_bandRect h1 h0)
  have hr' : r.1 = 0 ∨ r.1 = 1 := (hΨ.end_iff r hr).1 (by rw [hre]; exact h1)
  have hor : r.1 = p.1 ∨ r.1 = q.1 := by
    rcases hp' with a | a <;> rcases hq' with b | b <;> rcases hr' with c | c <;>
      simp [a, b, c] at hne ⊢
  have hlast : (Ψ r).1 = (Ψ p).1 := by
    rcases hor with e | e
    · exact hΨ.end_fst hr hp e hr'
    · exact (hΨ.end_fst hr hq e hr').trans h.symm
  rw [hre] at hlast
  simp only at hlast
  rcases hΨp with e | e <;> rw [e] at hlast <;> norm_num at hlast

/-! ### Systems of bands in new parameters -/

section Bands

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Set M} {n n' m m' : ℕ}

variable (J X) in
/-- The maps `c i` and `a j` parametrise pairwise disjoint bands of the manifold `M`: embedded
annuli `c i` in the interior of `M` which avoid the set `X`, and embedded rectangles `a j` which
meet the set `X` exactly in their two ends. -/
structure IsEndedSystem (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Prop where
  /-- The annuli are embedded and disjoint. -/
  isBandFamily : IsBandFamily J c
  /-- The annuli avoid the set `X`. -/
  notMem : ∀ p ∈ bandSet c, p ∉ X
  /-- The rectangles are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (a j) bandRect
  /-- The rectangles are immersed. -/
  injective_mfderivWithin : ∀ j, ∀ p ∈ bandRect,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j) bandRect p)
  /-- The rectangles are embedded and disjoint. -/
  eq_of_eq : ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, a j p = a j' p' → j = j' ∧ p = p'
  /-- The points of the rectangles in `X` are the points of their ends. -/
  mem_iff : ∀ j, ∀ p ∈ bandRect, (a j p ∈ X ↔ p.1 = 0 ∨ p.1 = 1)
  /-- No annulus meets a rectangle. -/
  disjoint : Disjoint (bandSet c) (arcBandSet a)

/-- The systems of bands of the library are those whose ends lie in the boundary. -/
theorem isBandSystem_iff {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} :
    IsBandSystem J c a ↔ IsEndedSystem J (J.boundary M) c a := by
  refine ⟨fun h => ⟨h.1, ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.1, h.3, h.4, h.5, h.6, h.7⟩⟩
  rintro _ ⟨i, s, t, ht, rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.1.2.2.2.2 i s t ht)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Rectangles read in new parameters, the rectangles being renumbered, sweep out the same set. -/
theorem arcBandSet_comp (d : Fin m' → ℝ × ℝ → M) {ρ : Fin m → Fin m'} (hρ : Surjective ρ)
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectChange (Ψ j)) :
    arcBandSet (fun j => d (ρ j) ∘ Ψ j) = arcBandSet d := by
  simp only [arcBandSet, image_comp, (hΨ _).bijOn.image_eq]
  exact hρ.iUnion_comp fun j => d j '' bandRect

/-- A system of bands read in new parameters, the bands being renumbered, is a system of bands. -/
theorem IsEndedSystem.comp {b : Fin n' → ℝ × ℝ → M} {d : Fin m' → ℝ × ℝ → M}
    (h : IsEndedSystem J X b d) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectChange (Ψ j)) :
    IsEndedSystem J X (fun i => b (π i) ∘ Φ i) (fun j => d (ρ j) ∘ Ψ j) := by
  have hm : ∀ j, MapsTo (Ψ j) bandRect bandRect := fun j => (hΨ j).bijOn.mapsTo
  have hset := bandSet_comp_annulusReparam h.isBandFamily.2.1 hπ.2 hΦ
  refine ⟨h.isBandFamily.comp_annulusReparam hπ.1 hΦ, fun p hp => h.notMem p (hset ▸ hp),
    fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_, fun j p hp => ?_, ?_⟩
  · exact (h.contMDiffOn (ρ j)).comp (contMDiffOn_iff_contDiffOn.2 (hΨ j).contDiffOn) (hm j)
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (d (ρ j)) bandRect (Ψ j p) :=
      ((h.contMDiffOn (ρ j)).mdifferentiableOn (by simp)) _ (hm j hp)
    have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Ψ j) bandRect p :=
      ((contMDiffOn_iff_contDiffOn.2 (hΨ j).contDiffOn).mdifferentiableOn (by simp)) p hp
    rw [mfderivWithin_comp p hd1 hd2 (hm j) (TangleStack.uniqueMDiffOn_bandRect p hp),
      mfderivWithin_eq_fderivWithin]
    exact (h.injective_mfderivWithin (ρ j) _ (hm j hp)).comp ((hΨ j).injective_fderivWithin p hp)
  · obtain ⟨hjj, hpp⟩ := h.eq_of_eq (ρ j) (ρ j') _ (hm j hp) _ (hm j' hp') heq
    obtain rfl := hρ.1 hjj
    exact ⟨rfl, (hΨ j).bijOn.injOn hp hp' hpp⟩
  · exact (h.mem_iff (ρ j) _ (hm j hp)).trans ((hΨ j).end_iff p hp)
  · rw [hset, arcBandSet_comp d hρ.2 hΨ]
    exact h.disjoint

/-- The annuli of a system of bands can be thinned. -/
theorem IsEndedSystem.clampedBand {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsEndedSystem J X c a) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsEndedSystem J X (KRel.clampedBand l c) a where
  isBandFamily := h.isBandFamily.clampedBand hl
  notMem p hp := h.notMem p (bandSet_clampedBand_subset c hl hp)
  contMDiffOn := h.contMDiffOn
  injective_mfderivWithin := h.injective_mfderivWithin
  eq_of_eq := h.eq_of_eq
  mem_iff := h.mem_iff
  disjoint := h.disjoint.mono_left (bandSet_clampedBand_subset c hl)

/-- The bands of a system are connected, closed and pairwise disjoint. -/
theorem IsEndedSystem.pieces [T2Space M] {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsEndedSystem J X c a) :
    (∀ k, IsConnected (Sum.elim (band c) (fun j => a j '' bandRect) k)) ∧
      (∀ k, IsClosed (Sum.elim (band c) (fun j => a j '' bandRect) k)) ∧
      Pairwise (Disjoint on Sum.elim (band c) fun j => a j '' bandRect) := by
  have hd := Set.disjoint_left.1 h.disjoint
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j)
    · exact h.isBandFamily.isConnected_band i
    · exact ⟨⟨a j (0, 0), mem_image_of_mem _ (end_mem_bandRect (Or.inl rfl) (by simp))⟩,
        (isPreconnected_Icc.prod isPreconnected_Icc).image _ (h.contMDiffOn j).continuousOn⟩
  · rintro (i | j)
    · exact (h.isBandFamily.isCompact_band i).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
        (h.contMDiffOn j).continuousOn).isClosed
  · rintro (i | j) (i' | j') hne <;> rw [Function.onFun, Set.disjoint_left]
    · exact Set.disjoint_left.1
        (h.isBandFamily.pairwise_disjoint_band fun e => hne (congrArg Sum.inl e))
    · exact fun x hx hx' => hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i, hx⟩)
        (mem_iUnion.2 ⟨j', hx'⟩)
    · exact fun x hx hx' => hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i', hx'⟩)
        (mem_iUnion.2 ⟨j, hx⟩)
    · rintro x ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
      exact hne (congrArg Sum.inr (h.eq_of_eq j' j p' hp' p hp e).1.symm)

/-- An annulus is not a rectangle: it has no point in `X`. -/
theorem IsEndedSystem.band_ne {k₁ k₂ k₃ k₄ : ℕ} {b : Fin k₁ → ℝ × ℝ → M} {d₀ : Fin k₂ → ℝ × ℝ → M}
    {b₀ : Fin k₃ → ℝ × ℝ → M} {d : Fin k₄ → ℝ × ℝ → M} (hb : IsEndedSystem J X b d₀)
    (hd : IsEndedSystem J X b₀ d) (i : Fin k₁) (j : Fin k₄) : band b i ≠ d j '' bandRect := by
  intro heq
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := end_mem_bandRect (Or.inl rfl) (by simp)
  have hmem : d j (0, 0) ∈ band b i := heq ▸ mem_image_of_mem _ h00
  exact hb.notMem _ ((bandSet_eq_iUnion b).symm ▸ mem_iUnion.2 ⟨i, hmem⟩)
    ((hd.mem_iff j (0, 0) h00).2 (Or.inl rfl))

/-- Two systems of bands of a Hausdorff manifold with the same points have the same annuli and the
same rectangles. -/
theorem IsEndedSystem.exists_bijective [T2Space M] {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}
    (h : IsEndedSystem J X c a) (h' : IsEndedSystem J X c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m'), Bijective π ∧ Bijective ρ ∧
      (∀ i, band c i = band c' (π i)) ∧ ∀ j, a j '' bandRect = a' (ρ j) '' bandRect := by
  have key : ∀ {k l : ℕ} (b : Fin k → ℝ × ℝ → M) (d : Fin l → ℝ × ℝ → M),
      bandSystemSet b d = ⋃ x, Sum.elim (band b) (fun j => d j '' bandRect) x := fun b d => by
    rw [bandSystemSet, arcBandSet, bandSet_eq_iUnion, iUnion_sum]
    rfl
  rw [key, key] at hset
  obtain ⟨h1, h2, h3⟩ := h.pieces
  obtain ⟨h1', h2', h3'⟩ := h'.pieces
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv h1 h2 h3 h1' h2' h3' hset
  have hl : ∀ i, ∃ i', e (Sum.inl i) = Sum.inl i' := fun i => by
    rcases hk : e (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · have := he (Sum.inl i)
      rw [hk] at this
      exact absurd this (h.band_ne h' i j')
  have hr : ∀ j, ∃ j', e (Sum.inr j) = Sum.inr j' := fun j => by
    rcases hk : e (Sum.inr j) with i' | j'
    · have := he (Sum.inr j)
      rw [hk] at this
      exact absurd this.symm (h'.band_ne h i' j)
    · exact ⟨j', rfl⟩
  choose π hπ using hl
  choose ρ hρ using hr
  refine ⟨π, ρ, ⟨fun i i₂ hii => ?_, fun i' => ?_⟩, ⟨fun j j₂ hjj => ?_, fun j' => ?_⟩,
    fun i => ?_, fun j => ?_⟩
  · exact Sum.inl_injective (e.injective (by rw [hπ i, hπ i₂, hii]))
  · rcases hk : e.symm (Sum.inl i') with i | j
    · exact ⟨i, Sum.inl_injective (β := Fin m') (by rw [← hπ i, ← hk, e.apply_symm_apply])⟩
    · exact absurd ((e.symm_apply_eq.1 hk).trans (hρ j)) (by simp)
  · exact Sum.inr_injective (e.injective (by rw [hρ j, hρ j₂, hjj]))
  · rcases hk : e.symm (Sum.inr j') with i | j
    · exact absurd ((e.symm_apply_eq.1 hk).trans (hπ i)) (by simp)
    · exact ⟨j, Sum.inr_injective (α := Fin n') (by rw [← hρ j, ← hk, e.apply_symm_apply])⟩
  · have := he (Sum.inl i)
    rwa [hπ i] at this
  · have := he (Sum.inr j)
    rwa [hρ j] at this

end Bands

/-! ### Two presentations of one set -/

section Junction

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {X : Set (F × ℝ)} {n n' m m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- A family of annuli is a boundary tangle without ends. -/
theorem isTangleParam_elim0 (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    IsTangleParam I (∅ : Set F) c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) := by
  refine ⟨isBandSystem_elim0_right hc, fun j => j.elim0, fun j => j.elim0, fun p hp _ _ hb => ?_⟩
  rw [bandSystemSet_elim0_right] at hp
  obtain ⟨i, s, t, ht, rfl⟩ := hp
  exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hc.2.2.2.2 i s t ht))

variable [IsManifold I ∞ F] [T2Space F]

/-- **Two presentations of one set differ by changes of parameters.**  If two systems of bands in
the thickened surface of a Hausdorff surface have the same points, the bands of the first are the
bands of the second in another order, read in other parameters. -/
theorem exists_reparam (h : IsEndedSystem (I.prod 𝓘(ℝ, ℝ)) X c a)
    (h' : IsEndedSystem (I.prod 𝓘(ℝ, ℝ)) X c' a') (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m') (Φ : Fin n → ℝ × ℝ → ℝ × ℝ)
      (Ψ : Fin m → ℝ × ℝ → ℝ × ℝ), Bijective π ∧ Bijective ρ ∧ (∀ i, IsAnnulusReparam (Φ i)) ∧
      (∀ j, IsRectChange (Ψ j)) ∧ (∀ i s t, |t| ≤ 1 → c' (π i) (Φ i (s, t)) = c i (s, t)) ∧
      ∀ j, ∀ p ∈ bandRect, a' (ρ j) (Ψ j p) = a j p := by
  obtain ⟨π₀, ρ, hπ₀, hρ, hband, hrect⟩ := h.exists_bijective h' hset
  -- the annuli are the bands of a tangle without ends
  have hann : bandSet c = bandSet c' := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion, ← hπ₀.2.iUnion_comp fun i => band c' i]
    exact iUnion_congr hband
  obtain ⟨π, -, Φ, -, hπ, -, hΦ, -, hΦc, -⟩ :=
    (isTangleParam_elim0 h.isBandFamily).exists_reparam (isTangleParam_elim0 h'.isBandFamily)
      (by rw [bandSystemSet_elim0_right, bandSystemSet_elim0_right, hann])
  -- the rectangles
  have harc : ∀ j, ∃ Ψ : ℝ × ℝ → ℝ × ℝ, IsRectChange Ψ ∧
      ∀ p ∈ bandRect, a' (ρ j) (Ψ p) = a j p := by
    intro j
    have hinj' : InjOn (a' (ρ j)) bandRect := fun p hp q hq e =>
      (h'.eq_of_eq (ρ j) (ρ j) p hp q hq e).2
    obtain ⟨Ψ, hΨs, hΨm, hΨ⟩ := exists_contDiffOn_rect_transition (h.contMDiffOn j)
      (h'.contMDiffOn (ρ j)) hinj' (h'.injective_mfderivWithin (ρ j)) (hrect j).subset
    refine ⟨Ψ, ⟨hΨs, ⟨hΨm, fun p hp q hq e => ?_, fun q hq => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩,
      hΨ⟩
    · exact (h.eq_of_eq j j p hp q hq (by rw [← hΨ p hp, ← hΨ q hq, e])).2
    · obtain ⟨p, hp, hpq⟩ : a' (ρ j) q ∈ a j '' bandRect := by
        rw [hrect j]
        exact mem_image_of_mem _ hq
      exact ⟨p, hp, hinj' (hΨm hp) hq ((hΨ p hp).trans hpq)⟩
    · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' (ρ j)) bandRect
          (Ψ p) := ((h'.contMDiffOn (ρ j)).mdifferentiableOn (by simp)) _ (hΨm hp)
      have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Ψ bandRect p :=
        ((contMDiffOn_iff_contDiffOn.2 hΨs).mdifferentiableOn (by simp)) p hp
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' (ρ j) ∘ Ψ) bandRect p :=
        mfderivWithin_congr (fun x hx => (hΨ x hx).symm) (hΨ p hp).symm
      have hinj := h.injective_mfderivWithin j p hp
      rw [hcongr, mfderivWithin_comp p hd1 hd2 hΨm (TangleStack.uniqueMDiffOn_bandRect p hp),
        mfderivWithin_eq_fderivWithin] at hinj
      exact Function.Injective.of_comp hinj
    · exact (h'.mem_iff (ρ j) (Ψ p) (hΨm hp)).symm.trans (by
        rw [hΨ p hp]
        exact h.mem_iff j p hp)
  choose Ψ hΨ hΨa using harc
  exact ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩

end Junction

/-! ### Smooth families of systems of bands -/

section Families

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' m m' : ℕ}

/-- The constant family at a system of bands is smooth. -/
theorem isSmoothBandDeformation_const {X : Set M} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsEndedSystem J X c a) : IsSmoothBandDeformation J (fun _ => c) fun _ => a :=
  ⟨fun i => (h.isBandFamily.1 i).comp contDiff_snd.contMDiff,
    fun j => (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2⟩

/-- A smooth family composed with a smooth function of the time is smooth. -/
theorem isSmoothBandDeformation_comp {c : ℝ → Fin n → ℝ × ℝ → M} {a : ℝ → Fin m → ℝ × ℝ → M}
    (h : IsSmoothBandDeformation J c a) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    IsSmoothBandDeformation J (fun u => c (τ u)) fun u => a (τ u) := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, q.2) :=
    contMDiff_iff_contDiff.2 ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  exact ⟨fun i => (h.1 i).comp hφ, fun j => (h.2 j).comp hφ.contMDiffOn fun q hq =>
    ⟨mem_univ _, hq.2⟩⟩

/-- The annuli of a smooth family can be thinned, by an amount which depends smoothly on the
time. -/
theorem isSmoothBandDeformation_clampedBand {c : ℝ → Fin n → ℝ × ℝ → M}
    {a : ℝ → Fin m → ℝ × ℝ → M} (h : IsSmoothBandDeformation J c a) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) :
    IsSmoothBandDeformation J (fun u => KRel.clampedBand (lam u) (c u)) a := by
  refine ⟨fun i => ?_, h.2⟩
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, KRel.clampWidth (lam q.1) q.2.2) :=
    contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (KRel.contDiff_clampWidth.comp
        ((hlam.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)))))
  exact (h.1 i).comp hφ

/-- A smooth family read in new parameters, the same at all times, is smooth. -/
theorem isSmoothBandDeformation_reparam {c : ℝ → Fin n' → ℝ × ℝ → M} {a : ℝ → Fin m' → ℝ × ℝ → M}
    (h : IsSmoothBandDeformation J c a) (π : Fin n → Fin n') (ρ : Fin m → Fin m')
    {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i)) {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΨ : ∀ j, IsRectChange (Ψ j)) :
    IsSmoothBandDeformation J (fun u i => c u (π i) ∘ Φ i) fun u j => a u (ρ j) ∘ Ψ j := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (q.1, Φ i q.2) :=
      contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((hΦ i).contDiff.comp contDiff_snd))
    exact (h.1 (π i)).comp hφ
  · have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, Ψ j q.2)) (univ ×ˢ bandRect) :=
      contMDiffOn_iff_contDiffOn.2 (contDiffOn_fst.prodMk
        ((hΨ j).contDiffOn.comp contDiffOn_snd fun q hq => hq.2))
    exact (h.2 (ρ j)).comp hφ fun q hq => ⟨mem_univ _, (hΨ j).bijOn.mapsTo hq.2⟩

/-- Two smooth families, the second beginning with the presentation at which the first ends, are
run through one after the other by a smooth family. -/
theorem isSmoothBandDeformation_timeConcat {c₁ c₂ : ℝ → Fin n → ℝ × ℝ → M}
    {a₁ a₂ : ℝ → Fin m → ℝ × ℝ → M} (h₁ : IsSmoothBandDeformation J c₁ a₁)
    (h₂ : IsSmoothBandDeformation J c₂ a₂) (hc : c₁ 1 = c₂ 0)
    (ha : ∀ j, EqOn (a₁ 1 j) (a₂ 0 j) bandRect) :
    IsSmoothBandDeformation J (KRel.timeConcat c₁ c₂) (KRel.timeConcat a₁ a₂) := by
  have k1 := isSmoothBandDeformation_comp h₁ (τ := fun u => Fibred.step (2 * u))
    (Fibred.contDiff_step.comp (by fun_prop))
  have k2 := isSmoothBandDeformation_comp h₂ (τ := fun u => Fibred.step (2 * u - 1))
    (Fibred.contDiff_step.comp (by fun_prop))
  have hlt : ∀ q : ℝ × ℝ × ℝ, q.1 < 5 / 8 → {p : ℝ × ℝ × ℝ | p.1 < 5 / 8} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_fst continuous_const).mem_nhds hq
  have hgt : ∀ q : ℝ × ℝ × ℝ, 3 / 8 < q.1 → {p : ℝ × ℝ × ℝ | 3 / 8 < p.1} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  -- on the rectangle, the arcs of the concatenation are those of the one or the other family
  have ha1 : ∀ j, ∀ p ∈ bandRect, ∀ u : ℝ, u < 5 / 8 →
      KRel.timeConcat a₁ a₂ u j p = a₁ (Fibred.step (2 * u)) j p := by
    intro j p hp u hu
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu']
    · rw [KRel.timeConcat_of_not_le hu', Fibred.step_eq_zero (by linarith),
        Fibred.step_eq_one (by linarith [not_le.1 hu'])]
      exact (ha j hp).symm
  have ha2 : ∀ j, ∀ p ∈ bandRect, ∀ u : ℝ, 3 / 8 < u →
      KRel.timeConcat a₁ a₂ u j p = a₂ (Fibred.step (2 * u - 1)) j p := by
    intro j p hp u hu
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
        Fibred.step_eq_zero (by linarith)]
      exact ha j hp
    · rw [KRel.timeConcat_of_not_le hu']
  refine ⟨fun i q => ?_, fun j q hq => ?_⟩
  · rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (k1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hlt q hq] with p hp
      rw [KRel.timeConcat_of_lt hc hp]
    · refine (k2.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hgt q (by linarith)] with p hp
      rw [KRel.timeConcat_of_gt hc hp]
  · rcases lt_or_ge q.1 (5 / 8) with hq' | hq'
    · refine (k1.2 j q hq).congr_of_eventuallyEq ?_ (ha1 j q.2 hq.2 q.1 hq')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hlt q hq'), self_mem_nhdsWithin] with p hp hp'
      exact ha1 j p.2 hp'.2 p.1 hp
    · refine (k2.2 j q hq).congr_of_eventuallyEq ?_ (ha2 j q.2 hq.2 q.1 (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hgt q (by linarith)), self_mem_nhdsWithin]
        with p hp hp'
      exact ha2 j p.2 hp'.2 p.1 hp

end Families

/-! ### Isotopy is transitive -/

section Isotopy

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A class of presentations of framed submanifolds of the thickened surface `F × ℝ` by annuli and
rectangles. -/
abbrev BandClass (F : Type*) :=
  ∀ {n m : ℕ}, (Fin n → ℝ × ℝ → F × ℝ) → (Fin m → ℝ × ℝ → F × ℝ) → Prop

variable (I) in
/-- The sets `L` and `L'` are joined by an isotopy through the class `P`: a smooth family of
presentations, in `P` at every time of `[0, 1]`, which gives `L` at the time `0` and `L'` at the
time `1`. -/
def BandJoined (P : BandClass F) (L L' : Set (F × ℝ)) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → F × ℝ) (a : ℝ → Fin m → ℝ × ℝ → F × ℝ),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, P (c u) (a u)) ∧
    L = bandSystemSet (c 0) (a 0) ∧ L' = bandSystemSet (c 1) (a 1)

variable (I) in
/-- The class `P` of presentations is *stable*: it consists of systems of bands with ends in `X`,
the annuli can be thinned, and the bands can be read in new parameters, where the changes of
parameters of the rectangles are those with the property `Q`, which all those have that occur
between two presentations in `P`. -/
structure IsStable (X : Set (F × ℝ)) (P : BandClass F) (Q : (ℝ × ℝ → ℝ × ℝ) → Prop) : Prop where
  /-- The presentations are systems of bands with ends in `X`. -/
  isEndedSystem : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ},
    P c a → IsEndedSystem (I.prod 𝓘(ℝ, ℝ)) X c a
  /-- The annuli can be thinned. -/
  clampedBand : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ},
    P c a → ∀ l ∈ Icc (0 : ℝ) 1, P (KRel.clampedBand l c) a
  /-- The changes of parameters between two presentations have the property `Q`. -/
  transition : ∀ {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}, P c a → P c' a' →
    ∀ (j : Fin m) (j' : Fin m') (Ψ : ℝ × ℝ → ℝ × ℝ), IsRectChange Ψ →
    (∀ p ∈ bandRect, a' j' (Ψ p) = a j p) → Q Ψ
  /-- Bands in new parameters. -/
  comp : ∀ {n m n' m' : ℕ} {c : Fin n' → ℝ × ℝ → F × ℝ} {a : Fin m' → ℝ × ℝ → F × ℝ}, P c a →
    ∀ {π : Fin n → Fin n'} {ρ : Fin m → Fin m'} {Φ : Fin n → ℝ × ℝ → ℝ × ℝ}
      {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ}, Bijective π → Bijective ρ → (∀ i, IsAnnulusReparam (Φ i)) →
      (∀ j, IsRectChange (Ψ j)) → (∀ j, Q (Ψ j)) →
      P (fun i => c (π i) ∘ Φ i) fun j => a (ρ j) ∘ Ψ j

/-- Isotopy through a class of presentations is symmetric. -/
theorem BandJoined.symm {P : BandClass F} {L L' : Set (F × ℝ)} (h : BandJoined I P L L') :
    BandJoined I P L' L := by
  obtain ⟨n, m, c, a, hsm, hP, hL, hL'⟩ := h
  exact ⟨n, m, fun u => c (1 - u), fun u => a (1 - u),
    isSmoothBandDeformation_comp hsm (contDiff_const.sub contDiff_id),
    fun u hu => hP (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simpa using hL',
    by simpa using hL⟩

/-- A set presented in the class is joined to itself. -/
theorem BandJoined.refl {P : BandClass F} {X : Set (F × ℝ)} {Q : (ℝ × ℝ → ℝ × ℝ) → Prop}
    (hP : IsStable I X P Q) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : P c a) : BandJoined I P (bandSystemSet c a) (bandSystemSet c a) :=
  ⟨n, m, fun _ => c, fun _ => a, isSmoothBandDeformation_const (hP.isEndedSystem h), fun _ _ => h,
    rfl, rfl⟩

/-- **Concatenation.**  An isotopy through a stable class of presentations which ends at `L'` is
followed by an isotopy from `L'` to `L''`, and the result begins with the same presentation. -/
theorem IsStable.exists_trans [IsManifold I ∞ F] [T2Space F] {P : BandClass F} {X : Set (F × ℝ)}
    {Q : (ℝ × ℝ → ℝ × ℝ) → Prop} (hP : IsStable I X P Q) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, P (c u) (a u)) {L' L'' : Set (F × ℝ)}
    (hL' : L' = bandSystemSet (c 1) (a 1)) (h' : BandJoined I P L' L'') :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
      IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) C A ∧ (∀ u ∈ Icc (0 : ℝ) 1, P (C u) (A u)) ∧
      C 0 = c 0 ∧ A 0 = a 0 ∧ L'' = bandSystemSet (C 1) (A 1) := by
  obtain ⟨n', m', c', a', hsm', hpar', hL'₂, hL''⟩ := h'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the second isotopy in the parameters of the end of the first
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ := exists_reparam
    (hP.isEndedSystem (hpar 1 h1)) (hP.isEndedSystem (hpar' 0 h0)) (hL'.symm.trans hL'₂)
  have hQ : ∀ j, Q (Ψ j) := fun j =>
    hP.transition (hpar 1 h1) (hpar' 0 h0) j (ρ j) (Ψ j) (hΨ j) (hΨa j)
  -- the annuli are thinned during the first isotopy and widened during the second
  have hcat := isSmoothBandDeformation_timeConcat
    (isSmoothBandDeformation_clampedBand hsm (lam := fun u => u) contDiff_id)
    (isSmoothBandDeformation_clampedBand (isSmoothBandDeformation_reparam hsm' π ρ hΦ hΨ)
      (lam := fun u => 1 - u) (contDiff_const.sub contDiff_id))
    (by
      rw [sub_zero]
      exact KRel.clampedBand_one_congr fun i s t ht => (hΦc i s t ht).symm)
    fun j p hp => (hΨa j p hp).symm
  refine ⟨_, _, hcat, fun u _ => ?_, ?_, KRel.timeConcat_zero _ _, ?_⟩
  · by_cases hu : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu, KRel.timeConcat_of_le hu]
      exact hP.clampedBand (hpar _ (Fibred.step_mem_Icc _)) _ (Fibred.step_mem_Icc _)
    · rw [KRel.timeConcat_of_not_le hu, KRel.timeConcat_of_not_le hu]
      have hv := Fibred.step_mem_Icc (2 * u - 1)
      exact hP.clampedBand (hP.comp (hpar' _ hv) hπ hρ hΦ hΨ hQ) _
        ⟨by linarith [hv.2], by linarith [hv.1]⟩
  · rw [KRel.timeConcat_zero, KRel.clampedBand_zero]
  · rw [KRel.timeConcat_one, KRel.timeConcat_one, sub_self, KRel.clampedBand_zero, hL'',
      bandSystemSet, bandSystemSet,
      bandSet_comp_annulusReparam (hP.isEndedSystem (hpar' 1 h1)).isBandFamily.2.1 hπ.2 hΦ,
      arcBandSet_comp (a' 1) hρ.2 hΨ]

/-- **Isotopy is transitive**, through every stable class of presentations of framed submanifolds
of the thickened surface of a Hausdorff surface. -/
theorem IsStable.trans [IsManifold I ∞ F] [T2Space F] {P : BandClass F} {X : Set (F × ℝ)}
    {Q : (ℝ × ℝ → ℝ × ℝ) → Prop} (hP : IsStable I X P Q) {L L' L'' : Set (F × ℝ)}
    (h : BandJoined I P L L') (h' : BandJoined I P L' L'') : BandJoined I P L L'' := by
  obtain ⟨n, m, c, a, hsm, hpar, hL, hL'⟩ := h
  obtain ⟨C, A, hC, hCP, h1, h2, hL''⟩ := hP.exists_trans hsm hpar hL' h'
  exact ⟨n, m, C, A, hC, hCP, by rw [h1, h2, hL], hL''⟩

/-- **Isotopies of presentations.**  An isotopy between two sets can be made to begin with any
given presentation of the first one. -/
theorem IsStable.exists_from [IsManifold I ∞ F] [T2Space F] {P : BandClass F} {X : Set (F × ℝ)}
    {Q : (ℝ × ℝ → ℝ × ℝ) → Prop} (hP : IsStable I X P Q) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : P c a) {L' : Set (F × ℝ)}
    (h' : BandJoined I P (bandSystemSet c a) L') :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
      IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) C A ∧ (∀ u ∈ Icc (0 : ℝ) 1, P (C u) (A u)) ∧
      C 0 = c ∧ A 0 = a ∧ L' = bandSystemSet (C 1) (A 1) :=
  hP.exists_trans (isSmoothBandDeformation_const (hP.isEndedSystem h)) (fun _ _ => h) rfl h'

end Isotopy

end Checks.BandIsotopy

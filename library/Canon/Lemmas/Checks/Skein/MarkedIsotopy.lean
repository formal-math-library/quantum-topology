/-
Isotopy of links of a marked surface is an equivalence relation.
-/
import Canon.Skein.MarkedLink
import Canon.Lemmas.Checks.Skein.BandIsotopy

/-!
# Isotopy of links of a marked surface is an equivalence relation

During an isotopy a link of a marked surface `(F, B)` has to remain such a link.  So an isotopy
(`Skein.MarkedLink.IsotopicB`) is a smooth family of parametrised links, and the set of isotopy
classes `Skein.MarkedLinkClass` is the quotient by the equivalence relation which isotopy generates.
In a Hausdorff surface isotopy is itself an equivalence relation, so two links have the same class
exactly when one isotopy joins them.

## Main results

* `Checks.MarkedIsotopy.isMarkedLinkParam_comp`: the bands of a link can be read in new
  parameters.
* `Checks.MarkedIsotopy.isotopicB_equivalence`: isotopy of links of a marked surface is an
  equivalence relation.
* `Checks.MarkedIsotopy.mk_eq_mk_iff`: two links have the same class exactly when they are
  isotopic.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.MarkedIsotopy

open Skein BandIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Set F} {n n' m m' : ℕ}

/-- An untwisted rectangle read in new parameters is untwisted. -/
theorem isUntwistedBand_comp {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g) {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hΨ : IsRectChange Ψ) : IsUntwistedBand I (g ∘ Ψ) := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := hg
  have hm : MapsTo Ψ bandRect bandRect := hΨ.bijOn.mapsTo
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun u j => G u j ∘ Ψ, ⟨fun i => i.elim0, fun j => ?_⟩, fun u hu => ?_,
    fun u hu p hp hp' => h3 u hu _ (hm hp) ((hΨ.end_iff p hp).2 hp'), fun p hp => h4 _ (hm hp),
    fun p hp => ?_⟩
  · have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, Ψ q.2)) (univ ×ˢ bandRect) :=
      contMDiffOn_iff_contDiffOn.2 (contDiffOn_fst.prodMk
        (hΨ.contDiffOn.comp contDiffOn_snd fun q hq => hq.2))
    exact (h1.2 j).comp hφ fun q hq => ⟨mem_univ _, hm hq.2⟩
  · have h := isBandSystem_iff.2 ((isBandSystem_iff.1 (h2 u hu)).comp bijective_id bijective_id
      (Φ := fun i => i.elim0) (fun i => i.elim0) fun _ => hΨ)
    have e : (fun i : Fin 0 => (Fin.elim0 (id i) : ℝ × ℝ → F × ℝ) ∘ (i.elim0 : ℝ × ℝ → ℝ × ℝ)) =
        Fin.elim0 := funext fun i => i.elim0
    rwa [e] at h
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (G 1 0 q).1) bandRect (Ψ p) :=
      (((h2 1 h01).2.1 0 _ (hm hp)).fst).mdifferentiableWithinAt (by simp)
    have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Ψ bandRect p :=
      ((contMDiffOn_iff_contDiffOn.2 hΨ.contDiffOn).mdifferentiableOn (by simp)) p hp
    have h := mfderivWithin_comp p hd1 hd2 hm (TangleStack.uniqueMDiffOn_bandRect p hp)
    rw [mfderivWithin_eq_fderivWithin] at h
    show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I ((fun q => (G 1 0 q).1) ∘ Ψ) bandRect p)
    rw [h]
    exact (h5 _ (hm hp)).comp (hΨ.injective_fderivWithin p hp)

/-- **A link in new parameters.**  A parametrisation of a link of a marked surface read in new
parameters, the bands being renumbered, is a parametrisation of a link. -/
theorem isMarkedLinkParam_comp {c : Fin n' → ℝ × ℝ → F × ℝ} {a : Fin m' → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam I B c a) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectChange (Ψ j)) :
    IsMarkedLinkParam I B (fun i => c (π i) ∘ Φ i) (fun j => a (ρ j) ∘ Ψ j) := by
  have hm : ∀ j, MapsTo (Ψ j) bandRect bandRect := fun j => (hΨ j).bijOn.mapsTo
  refine ⟨isBandSystem_iff.2 ((isBandSystem_iff.1 h.1).comp hπ hρ hΦ hΨ),
    fun j p hp q hq hpq ht => ?_, fun j t ht => ?_,
    fun j => isUntwistedBand_comp (h.2.2.2 (ρ j)) (hΨ j)⟩
  · exact h.2.1 (ρ j) _ (hm j hp) _ (hm j hq) ((hΨ j).end_fst hp hq hpq ht)
      (((hΨ j).end_iff p hp).2 ht)
  · have h0 : ((t, 0) : ℝ × ℝ) ∈ bandRect := end_mem_bandRect ht (by simp)
    obtain ⟨q, ⟨hq, hqt, hqB⟩, huniq⟩ := h.2.2.1 (ρ j) (Ψ j (t, 0)).1 (((hΨ j).end_iff _ h0).2 ht)
    obtain ⟨p, hp, rfl⟩ := (hΨ j).bijOn.surjOn hq
    have hp' : p.1 = 0 ∨ p.1 = 1 :=
      ((hΨ j).end_iff p hp).1 (hqt.symm ▸ ((hΨ j).end_iff _ h0).2 ht)
    refine ⟨p, ⟨hp, ((hΨ j).fst_eq_iff hp h0 hp' ht).1 hqt, hqB⟩, fun r ⟨hr, hrt, hrB⟩ => ?_⟩
    exact (hΨ j).bijOn.injOn hr hp (huniq _ ⟨hm j hr, (hΨ j).end_fst hr h0 hrt
      (by rw [hrt]; exact ht), hrB⟩)

/-- The parametrised links of a marked surface form a stable class of presentations. -/
theorem isStable (I : ModelWithCorners ℝ E H) (B : Set F) :
    IsStable I ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) (fun c a => IsMarkedLinkParam I B c a)
      fun _ => True where
  isEndedSystem h := isBandSystem_iff.1 h.1
  clampedBand h _ hl := ⟨isBandSystem_iff.2 ((isBandSystem_iff.1 h.1).clampedBand hl), h.2⟩
  transition _ _ _ _ _ _ _ := trivial
  comp h _ _ _ _ hπ hρ hΦ hΨ _ := isMarkedLinkParam_comp h hπ hρ hΦ hΨ

variable [IsManifold I ∞ F] [T2Space F]

/-- **Isotopy of links of a marked surface is an equivalence relation**, in a Hausdorff surface. -/
theorem isotopicB_equivalence : Equivalence (MarkedLink.IsotopicB (I := I) (B := B)) where
  refl L := by
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    have := BandJoined.refl (isStable I B) h
    rw [← hL] at this
    exact this
  symm h := BandJoined.symm h
  trans h h' := (isStable I B).trans h h'

/-- **The isotopy classes.**  Two links of a marked surface have the same class exactly when one
isotopy joins them. -/
theorem mk_eq_mk_iff {L L' : MarkedLink I B} :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' ↔ L.IsotopicB L' :=
  Quot.eq.trans isotopicB_equivalence.eqvGen_iff

end Checks.MarkedIsotopy

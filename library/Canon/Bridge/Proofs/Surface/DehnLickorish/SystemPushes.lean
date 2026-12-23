/-
The pushes of the capped group of a system.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Bridge.Proofs.Surface.DehnLickorish.ExtraCurve
import Canon.Bridge.Proofs.Surface.DehnLickorish.PushesTop
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Surface.HumphriesSystem

/-!
# The pushes of the capped group

The curves `c 3, …, c (2 g)` of a system are a chain of full length on the surface cut along `c 1`
and capped, and their twists, as well as those along the parallels of the band through a new
point, are in the capped group; so every loop at that point off the other is a push.

## Main results

* `Surface.DehnLickorish.pushes_cappedGroup_eq_top`: given the band through the point;
* `Surface.DehnLickorish.exists_pushes_eq_top`: for every system, of whose twists that about
  `c 2` is not needed.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace Surface.DehnLickorish

variable {g : ℕ} {S : ClosedOrientedManifold 2}
  {H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier))}
  {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

/-- The labels `1, …, 2 g` and `0` of a system of genus at least two. -/
theorem mem_humphriesIndices_of_le {i : ℕ} (hg : 2 ≤ g) (hi : i ≤ 2 * g) :
    i ∈ humphriesIndices g := by
  rw [humphriesIndices, if_pos hg, Finset.mem_range]; omega

/-- All loops at a new point off the other are pushes of the capped group, given a band through
the one off the other with parallels the curve `c 3` and a curve with the twist of the
subgroup. -/
theorem pushes_cappedGroup_eq_top (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hconn : IsConnected (c 1).rangeᶜ)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hH : ∀ i ∈ humphriesIndices g, i ≠ 2 → ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      Set.range (fun x => e (x, 0)) = (c i).range → Band.twistClass S.orientation he 1 ∈ H)
    (C : (c 1).CutAndCap) {p q : C.surface.carrier}
    (hpq : ({q, p} : Set C.surface.carrier) = C.centres)
    {e : ℝ × ℝ → C.surface.carrier} (he : IsAnnularBand (𝓡 2) e) (hep : e (0, 0) = p)
    (heq : q ∉ Set.range e)
    (hup : (Set.range fun t : ℝ => e (t, 1)) = C.toFun '' (c 3).range)
    (hdown : ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
      Set.range (fun x : ℝ => b (x, 0)) = Set.range (fun x : ℝ => C.invFun (e (x, -1))) →
        Band.twistClass S.orientation hb 1 ∈ H)
    {r : ℝ} (v : Path ((0 : ℝ), (0 : ℝ)) (r, 1))
    (hv : ∀ t, ∀ j, 4 ≤ j → j ≤ 2 * g → e (v t) ∉ C.toFun '' (c j).range)
    {y : puncturedAt q} (hy : (y : C.surface.carrier) = p) :
    pushes (punctureGroup q (C.cappedGroup H)) y = ⊤ := by
  have := hS.connectedSpace
  have := SimpleClosedCurve.CutAndCap.connectedSpace_surface (c := C) hconn
  have hcard : homTwoCard S.carrier = 2 ^ (2 * (g - 1 + 1)) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  have hidx : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g := mem_humphriesIndices_of_le hg
  have hoff : ∀ i, 3 ≤ i → i ≤ 2 * g → (c i).range ⊆ (c 1).rangeᶜ := fun i h3 hi => by
    rw [subset_compl_iff_disjoint_right]
    exact hdisj i (hidx hi) 1 (hidx (by omega)) (by omega) (by unfold humphriesMeets; omega)
  -- the chain of the capped surface
  classical
  have hex : ∀ k : ℕ, ∃ δ : SimpleClosedCurve (𝓡 2) C.surface.carrier,
      1 ≤ k → k ≤ 2 * (g - 1) →
        (∀ t, δ t = C.toFun (c (k + 2) t)) ∧ δ.range = C.toFun '' (c (k + 2)).range := fun k => by
    by_cases hk : 1 ≤ k ∧ k ≤ 2 * (g - 1)
    · exact (C.exists_curve_toFun (c (k + 2)) (hoff _ (by omega) (by omega))).imp fun δ h _ _ => h
    · exact (C.exists_curve_toFun (c 3) (hoff 3 le_rfl (by omega))).imp
        fun δ _ h1 h2 => absurd ⟨h1, h2⟩ hk
  choose d hd using hex
  have hchain : IsTransverseChain d (2 * (g - 1)) := by
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 => ?_⟩
    · exact SimpleClosedCurve.CutAndCap.isTransverse_toFun
        (hmeet (i + 2) (hidx (by omega)) (i + 3) (hidx (by omega))
          (.inl ⟨by omega, rfl⟩)).1
        (hoff _ (by omega) (by omega)) (hoff _ (by omega) (by omega))
        (hd i h1 (by omega)).1 (hd (i + 1) (by omega) h2).1
    · rw [(hd i h1 (by omega)).2, (hd (i + 1) (by omega) h2).2,
        SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun (hoff _ (by omega) (by omega))
          (hoff _ (by omega) (by omega))]
      exact (hmeet (i + 2) (hidx (by omega)) (i + 3) (hidx (by omega))
        (.inl ⟨by omega, rfl⟩)).2
    · rw [(hd i h1 (by omega)).2, (hd j (by omega) h3).2, disjoint_iff_inter_eq_empty,
        ← C.leftInvOn.injOn.image_inter (hoff _ (by omega) (by omega))
          (hoff _ (by omega) (by omega)),
        (hdisj (i + 2) (hidx (by omega)) (j + 2) (hidx (by omega)) (by omega)
          (by unfold humphriesMeets; omega)).inter_eq, image_empty]
  have hall : ∀ i, i ≤ 2 * g → i ≠ 2 → ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
      Set.range (fun x : ℝ => b (x, 0)) = (c i).range → Band.twistClass S.orientation hb 1 ∈ H :=
    fun i hi h2 b hb hr => Transitivity.twistClass_mem_of_positive H (hH i (hidx hi) h2) hb hr
  have hnc : ∀ z ∈ C.centres, z ∉ chainSupport d (2 * (g - 1)) := fun z hz hmem => by
    obtain ⟨k, h1, h2, hk⟩ := mem_chainSupport.1 hmem
    rw [(hd k h1 h2).2] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact C.mapsTo_toFun (hoff _ (by omega) (by omega) hx) hz
  have hpc : p ∈ C.centres := hpq ▸ mem_insert_of_mem _ rfl
  have hqc : q ∈ C.centres := hpq ▸ mem_insert _ _
  -- off the middle the band avoids both new points
  have hmid : ∀ u : ℝ × ℝ, u.2 ≠ 0 → e u ∉ C.centres := fun u hu hmem => by
    rw [← hpq] at hmem
    rcases hmem with h | h
    · exact heq ⟨u, h⟩
    · exact hu (he.injective_mod u (0, 0) (h.trans hep.symm)).1
  refine pushes_punctureGroup_eq_top hchain (by omega) (C.homTwoCard_surface hconn hcard)
    (hnc q hqc) (hnc p hpc) he hep heq ?_ v (fun t j h2 hj => ?_) ?_ ?_ (fun i h1 h2 b hb hbr hbc =>
      ?_) hy
  · rw [(hd 1 le_rfl (by omega)).2]
    exact hup
  · rw [(hd j (by omega) hj).2]
    exact hv t _ (by omega) (by omega)
  · refine SimpleClosedCurve.CutAndCap.twistHomeomorph_mem_cappedGroup _ (fun u hu => ?_)
      fun b hb hr => hall 3 (by omega) (by omega) b hb (hr.trans ?_)
    · exact hmid _ (show u.2 + 1 ≠ 0 by linarith [(abs_le.1 hu).1])
    · change (Set.range fun x : ℝ => C.invFun (e (x, 0 + 1))) = _
      rw [zero_add, show (fun x : ℝ => C.invFun (e (x, 1))) = C.invFun ∘ fun x : ℝ => e (x, 1)
        from rfl, range_comp, hup, C.leftInvOn.image_image' (hoff 3 le_rfl (by omega))]
  · refine SimpleClosedCurve.CutAndCap.twistHomeomorph_mem_cappedGroup _ (fun u hu => ?_)
      fun b hb hr => hdown b hb (hr.trans ?_)
    · exact hmid _ (show u.2 + -1 ≠ 0 by linarith [(abs_le.1 hu).2])
    · change (Set.range fun x : ℝ => C.invFun (e (x, 0 + -1))) = _
      rw [zero_add]
  · refine SimpleClosedCurve.CutAndCap.twistHomeomorph_mem_cappedGroup hb (fun u _ hu => ?_)
      fun b' hb' hr => hall (i + 2) (by omega) (by omega) b' hb' (hr.trans ?_)
    · exact hbr ⟨u, rfl⟩ (by rw [pair_comm, hpq]; exact hu)
    · rw [show (fun x : ℝ => C.invFun (b (x, 0))) = C.invFun ∘ fun x : ℝ => b (x, 0) from rfl,
        range_comp, hbc, (hd i h1 h2).2, C.leftInvOn.image_image' (hoff _ (by omega) (by omega))]

/-- For a system with the twists other than that about `c 2` in a subgroup, all loops at one new point off the other are pushes of
the capped group. -/
theorem exists_pushes_eq_top (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hH : ∀ i ∈ humphriesIndices g, i ≠ 2 → ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      Set.range (fun x => e (x, 0)) = (c i).range → Band.twistClass S.orientation he 1 ∈ H)
    (hconn : IsConnected (c 1).rangeᶜ) (C : (c 1).CutAndCap) :
    ∃ (q : C.surface.carrier) (y : puncturedAt q),
      ({q, (y : C.surface.carrier)} : Set C.surface.carrier) = C.centres ∧
        pushes (punctureGroup q (C.cappedGroup H)) y = ⊤ := by
  have := hS.connectedSpace
  have hcard : homTwoCard S.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  obtain ⟨e, p, q, he, hpq, hne, hep, heq, hup, hdown, r, v, hv⟩ :=
    exists_band_through_centre hg hcard hmeet hdisj C
  have h0 : 0 ∈ humphriesIndices g := mem_humphriesIndices_of_le hg (by omega)
  have hoff : (c 0).range ⊆ (c 1).rangeᶜ := subset_compl_iff_disjoint_right.2
    (hdisj 0 h0 1 (mem_humphriesIndices_of_le hg (by omega)) zero_ne_one
      (by unfold humphriesMeets; omega))
  refine ⟨q, ⟨p, hne⟩, (pair_comm q p).trans hpq.symm,
    pushes_cappedGroup_eq_top hg hS hconn hmeet hdisj hH C ((pair_comm q p).trans hpq.symm) he hep
      heq hup (fun b hb hr => Transitivity.twistClass_mem_of_positive H (hH 0 h0 (by omega)) hb (hr.trans ?_))
      v hv rfl⟩
  rw [show (fun x : ℝ => C.invFun (e (x, -1))) = C.invFun ∘ fun x : ℝ => e (x, -1) from rfl,
    range_comp, hdown, C.leftInvOn.image_image' hoff]

end Surface.DehnLickorish

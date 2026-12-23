/-
Links of choices at banded points, read in squeezed coordinates at the points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BlackboardFlat
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureSets
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughLinks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCut
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# Links of choices at the points

Space is squeezed into the window of levels below eleven, keeping the levels up to ten and the
upward vector over the middle of the slab.  In the coordinates at the banded points followed by
the squeeze, flat pictures carried through a gluing become framed sets of the strip and of the
box, and the lines of the strands beyond the window are the same for all pictures.

## Main results

* `GilmerMasbaum.exists_windowSqueeze`: the squeeze.
* `GilmerMasbaum.exists_sectorLinks`: the links of choices at the points.
-/

noncomputable section

open Set Function Module Bundle BordismB
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift loopedRow meridianAt)
open Canon.Skein.BoxAlgebra (IsFieldAlong flatPt coreSet)
open WRT (cableRow)
open scoped Manifold ContDiff Topology
open Filter (Eventually)

namespace GilmerMasbaum

open Canon.Skein (vertical axisAffine axisScale)
open Canon.Skein.BoxAlgebra (flatPt mem_planarLift_iff)

/-- The plane of height zero goes to the middle of the slab. -/
lemma slabMap_flatPt (H : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    slabMap H (flatPt z) = !₂[(H z).1, (H z).2, 1 / 2] := by
  ext k
  fin_cases k <;> simp [slabMap, flatPt, Canon.Skein.Encircling.graphPt]

/-- **Coordinates squeezed into the window.**  The levels of the coordinates go below eleven,
those up to ten are kept, and over the middle of the slab the squeeze is one of the plane which
keeps the upward vector. -/
theorem exists_windowSqueeze :
    ∃ (h : ℝ → ℝ) (Γ : Space → Space), (∀ x, |x| ≤ 10 → h x = x) ∧ StrictMono h ∧
      (∀ x, |h x| < 11) ∧
      IsPositiveEmbedding (Canon.standardOrientation 3) Γ ∧ (∀ p, Γ p 1 ∈ range h) ∧
      (∀ p : Space, |p 0| ≤ 10 → |p 1| ≤ 10 → |p 2| ≤ 10 → Γ p = p) ∧
      ∀ H : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ H → ∀ z,
        framed (𝓡 3) (Γ ∘ slabMap H) (flatPt z, vertical) =
          framed (𝓡 3) (slabMap id) (flatPt (h (H z).1, h (H z).2), vertical) := by
  obtain ⟨h, ι, hid, hm, hb, hιk, hι, hpos, -, -, -⟩ :=
    Canon.Skein.BoxAlgebra.exists_cubeSqueeze isPositiveEmbedding_slabMap_id
      (show (0 : ℝ) < 10 by norm_num)
  set a : Fin 3 → ℝ := ![1, 1, 1 / 2]
  set c : Space := !₂[0, 0, -(1 / 4)]
  let Γ : Space → Space := (slabMap id ∘ ι) ∘ axisAffine a c
  have hΓk : ∀ p : Space, Γ p 0 = h (p 0) ∧ Γ p 1 = h (p 1) ∧
      Γ p 2 = 1 / 2 + 2 * h ((p 2 - 1 / 2) / 2) := fun p => by
    simp only [Γ, comp_apply, slabMap_zero, slabMap_one, slabMap_two, id_eq, hιk]
    refine ⟨congrArg h ?_, congrArg h ?_, congrArg (fun x => 1 / 2 + 2 * h x) ?_⟩ <;>
      simp [axisAffine, a, c]
    ring
  refine ⟨h, Γ, hid, hm, fun x => (hb x).trans_eq (by norm_num), hpos.comp_axisAffine
    (fun k => by fin_cases k <;> simp [a]) c, fun p => ⟨_, (hΓk p).2.1.symm⟩,
    fun p h0 h1 h2 => ?_, fun H hH z => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hΓk p
    obtain ⟨l2, u2⟩ := abs_le.1 h2
    ext k
    fin_cases k
    · exact e0.trans (hid _ h0)
    · exact e1.trans (hid _ h1)
    · refine e2.trans ?_
      rw [hid _ (abs_le.2 ⟨by linarith, by linarith⟩)]
      show 1 / 2 + 2 * ((p 2 - 1 / 2) / 2) = p 2
      ring
  · have hΓ : ContDiff ℝ ∞ Γ := ((contDiff_slabMap contDiff_id).comp hι).comp
      ((axisScale a).contDiff.add contDiff_const)
    have hv : ∀ f : Space → Space, ∀ p : Space, Differentiable ℝ f →
        (∀ᶠ t in 𝓝 (0 : ℝ), f (p + t • vertical) = f p + t • ((2 : ℝ) • vertical)) →
        fderiv ℝ f p vertical = (2 : ℝ) • vertical := fun f p hf he => by
      have hl : HasDerivAt (fun t : ℝ => p + t • vertical) vertical 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vertical : Space)).const_add p
      have h1 := (hf p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have h2 : HasDerivAt (fun t : ℝ => f p + t • ((2 : ℝ) • vertical : Space))
          ((2 : ℝ) • vertical) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • vertical : Space)).const_add (f p)
      exact h1.unique (h2.congr_of_eventuallyEq he)
    have hp : Γ (slabMap H (flatPt z)) = slabMap id (flatPt (h (H z).1, h (H z).2)) := by
      obtain ⟨e0, e1, e2⟩ := hΓk (slabMap H (flatPt z))
      rw [slabMap_flatPt] at e0 e1 e2 ⊢
      rw [slabMap_flatPt]
      ext k
      fin_cases k
      · simpa using e0
      · simpa using e1
      · simpa [hid 0 (by norm_num)] using e2
    refine TotalSpace.ext hp (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (Γ ∘ slabMap H) (flatPt z) vertical =
      mfderiv (𝓡 3) (𝓡 3) (slabMap id) (flatPt (h (H z).1, h (H z).2)) vertical
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    refine (hv (Γ ∘ slabMap H) (flatPt z)
      ((hΓ.comp (contDiff_slabMap hH)).differentiable (by simp)) ?_).trans
      (hv (slabMap id) (flatPt (h (H z).1, h (H z).2))
        ((contDiff_slabMap contDiff_id).differentiable (by simp)) ?_).symm
    swap
    · refine Filter.Eventually.of_forall fun t => ?_
      ext k
      fin_cases k <;> simp [vertical, flatPt, Canon.Skein.Encircling.graphPt]
      ring
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Real.ball_eq_Ioo] at ht
      obtain ⟨e0, e1, e2⟩ := hΓk (slabMap H (flatPt z + t • vertical))
      obtain ⟨f0, f1, f2⟩ := hΓk (slabMap H (flatPt z))
      have hsl : ∀ k : Fin 3, slabMap H (flatPt z + t • vertical) k =
          slabMap H (flatPt z) k + (if k = 2 then 2 * t else 0) := fun k => by
        fin_cases k <;> simp [vertical, slabMap]
        ring
      rw [hsl, if_neg (by decide), add_zero, ← f0] at e0
      rw [hsl, if_neg (by decide), add_zero, ← f1] at e1
      rw [hsl, if_pos rfl] at e2
      have hz2 : slabMap H (flatPt z) 2 = 1 / 2 := by rw [slabMap_flatPt]; rfl
      rw [hz2, show ((1 / 2 + 2 * t - 1 / 2) / 2 : ℝ) = t by ring,
        hid _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)] at e2
      rw [hz2, show ((1 / 2 - 1 / 2) / 2 : ℝ) = 0 by ring, hid 0 (by norm_num)] at f2
      ext k
      fin_cases k
      · simpa [vertical] using e0
      · simpa [vertical] using e1
      · show Γ (slabMap H (flatPt z + t • vertical)) 2 =
          Γ (slabMap H (flatPt z)) 2 + t * (2 * vertical 2)
        rw [e2, f2]
        simp [vertical]
        ring

/-- The bands of a flat picture lie in the window. -/
theorem IsFlatPicture.subset_window {m n N M : ℕ} {S : Set (ℝ × ℝ)}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n S b a) :
    Skein.bandSet b ∪ Skein.arcSet a ⊆ pictureWindow := fun z hz => by
  obtain ⟨o1, o2⟩ := abs_lt.1 (h.over_interval z hz)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rcases hz with ⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩
  · exact (interior_subset (h.param.2.1 j s t ht) : b j (s, t) ∈ pictureRegion)
  · exact (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1

/-- The middle lines of a flat picture lie on its bands. -/
theorem IsFlatPicture.core_subset {m n N M : ℕ} {S : Set (ℝ × ℝ)}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n S b a) :
    S ⊆ Skein.bandSet b ∪ Skein.arcSet a := by
  rw [← h.core_eq]
  rintro z (⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
  · exact Or.inl ⟨j, s, 0, by simp, rfl⟩
  · exact Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩

/-- The points strictly between the ends of the cylinder are inner ones. -/
theorem isInteriorPoint_of_level {S : ClosedOrientedManifold 2} {z : (cylinder S).carrier}
    (hz : ((cylinderDiffeomorph S z).1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint z := by
  rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb : z ∈ (𝓡∂ (2 + 1)).boundary (cylinder S).carrier := hb
  rw [(cylinder S).boundary_eq, mem_union,
    mem_inCollar_image_iff_of_cylinder (cylinder S) (cylinderDiffeomorph S) (fun _ => rfl),
    mem_outCollar_image_iff_of_cylinder (cylinder S) (cylinderDiffeomorph S) (fun _ => rfl)] at hb
  rcases hb with hb | hb <;> linarith [hz.1, hz.2]

/-- A point on the row of a box is over the box. -/
theorem abs_le_of_row {Y c : ℝ} {a b : ℕ} {B : PetalBox Y c a b} {p : ℝ × ℝ}
    (h : ∃ r, p.1 = B.row r) : |p.1| ≤ 1 := by
  obtain ⟨r, hr⟩ := h
  rw [hr]
  exact (B.abs_row_lt r).le.trans (by norm_num)

/-- The tangle of a lollipop below the hole lies over twice the interval. -/
theorem abs_sub_lt_two_lowerSet {e c n : ℕ} {T : Set (ℝ × ℝ)}
    (h : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack c n (lowerSet e c T) succ γ) : ∀ z ∈ T, |z.1 - 3| < 2 := by
  obtain ⟨ι, _, succ, γ, hγ⟩ := h
  exact fun z hz => (hγ.over_interval z (Or.inl (Or.inl hz))).trans (by norm_num)

/-- The tangle of a lollipop above the hole lies over twice the interval. -/
theorem abs_sub_lt_two_upperSet {e c n : ℕ} {T : Set (ℝ × ℝ)}
    (h : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack n c (upperSet e c T) succ γ) : ∀ z ∈ T, |z.1 - 3| < 2 := by
  obtain ⟨ι, _, succ, γ, hγ⟩ := h
  exact fun z hz => (hγ.over_interval z (Or.inl (Or.inl hz))).trans (by norm_num)

/-- Two lollipops are lines of strands near the edges. -/
theorem edge_sector {c c' : ℕ} {A A' : Set (ℝ × ℝ)}
    (h₁ : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack c 0 A succ γ)
    (h₁c : ∀ z ∈ A, z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2)
    (h₂ : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack 0 c' A' succ γ)
    (h₂c : ∀ z ∈ A', 11 / 2 < z.2) :
    ∀ w ∈ A ∪ A', |w.2| ≤ 43 / 2 ∨
      w ∈ strandLines c (Icc (-24) (-21)) ∪ strandLines c' (Icc 21 24) := by
  obtain ⟨ι, _, succ, γ, hγ⟩ := h₁
  obtain ⟨ι', _, succ', γ', hγ'⟩ := h₂
  rintro w (hw | hw) <;> refine or_iff_not_imp_left.2 fun hne => ?_ <;>
    rw [abs_le, not_and_or, not_le, not_le] at hne
  · exact Or.inl (hγ.below.subset ⟨hw, show w.2 ≤ -21 by
      rcases hne with h | h <;> linarith [(h₁c w hw).1]⟩)
  · exact Or.inr (hγ'.above.subset ⟨hw, show 21 ≤ w.2 by
      rcases hne with h | h <;> linarith [h₂c w hw]⟩)

/-- A stick is made of lines of strands near the edges. -/
theorem edge_stick {c : ℕ} {W : Set (ℝ × ℝ)} (hW : ∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) :
    ∀ w ∈ stickSet c W, |w.2| ≤ 43 / 2 ∨
      w ∈ strandLines c (Icc (-24) (-21)) ∪ strandLines c (Icc 21 24) := by
  rintro w ((⟨u, hu, rfl⟩ | ⟨hv, hr⟩) | ⟨hv, hr⟩)
  · refine Or.inl (abs_le.2 ?_)
    obtain ⟨l, u'⟩ := (hW u hu).2
    simp only [sectorMap]
    constructor <;> linarith
  · rcases le_or_gt w.2 (-21) with h | h
    · exact Or.inr (Or.inl ⟨⟨hv.1, h⟩, hr⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith [hv.2]⟩)
  · rcases le_or_gt 21 w.2 with h | h
    · exact Or.inr (Or.inr ⟨⟨h, hv.2⟩, hr⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith [hv.1], by linarith⟩)

/-- Bands of meridians avoid the pictures at a point without levels. -/
theorem disjoint_pictures_of_noLevels {S : ExtendedSurface} (P : WRT.BandedPoints S)
    {Φ : Fin P.count → Space → (cylinder S.surface).carrier} {θ τ : Fin P.count → ℝ → ℝ}
    (hpt : ∀ i j, ∀ z ∈ pictureWindow, ∀ p : Space, Φ j p = pictureChart P (θ i) i z →
      j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ i z.2 = τ i (p 1))
    {s : Fin P.count → Finset ℝ} {A : Set Space} {K : Set (cylinder S.surface).carrier}
    (hK : K ⊆ ⋃ i, ⋃ (_ : (s i).Nonempty), Φ i '' A) {i : Fin P.count} (hi : ¬(s i).Nonempty)
    {Y : Set (ℝ × ℝ)} (hY : Y ⊆ pictureWindow) :
    Disjoint K (pictureChart P (θ i) i '' Y) := by
  rw [disjoint_left]
  rintro x hx ⟨z, hz, rfl⟩
  obtain ⟨j, hj, p, -, hp⟩ := mem_iUnion₂.1 (hK hx)
  exact hi ((hpt i j z (hY hz) p hp).1 ▸ hj)

section Links

open Canon.Skein (modelBox isOpen_modelBox)

variable {S : ExtendedSurface} (P : WRT.BandedPoints S)

/-- **Links of choices at the points.**  At every point a choice is a flat picture of which the
part in the squeezed window is a set of the strip and a set of the box and the rest are lines of
the strands, with levels of meridians.  Carried through a gluing of a filling, the cylinder and a
test the choices give links which agree off coordinates at the points and which in these are the
framed points of the choices. -/
theorem exists_sectorLinks {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) 1)
    {Φ : Fin P.count → Space → (cylinder S.surface).carrier} {τ : Fin P.count → ℝ → ℝ}
    (hΦ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ Φ i))
    (hΦd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hΦI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (Φ i p))
    (hθτ : ∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v)
    (hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      Φ i !₂[z.1, z.2, 1 / 2] = pictureChart P (θ i) i z)
    (hpt : ∀ i j, ∀ z ∈ pictureWindow, ∀ p : Space, Φ j p = pictureChart P (θ i) i z →
      j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ i z.2 = τ i (p 1))
    {h : ℝ → ℝ} (hh : ∀ x, |x| ≤ 10 → h x = x) (hb : ∀ x, |h x| < 11) {Γ : Space → Space}
    (hΓ : IsPositiveEmbedding (Canon.standardOrientation 3) Γ) (hΓ1 : ∀ p, Γ p 1 ∈ range h)
    (hΓ0 : ∀ p : Space, |p 0| ≤ 10 → |p 1| ≤ 10 → |p 2| ≤ 10 → Γ p = p)
    (hΓv : ∀ H : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ H → ∀ z,
      framed (𝓡 3) (Γ ∘ slabMap H) (flatPt z, vertical) =
        framed (𝓡 3) (slabMap id) (flatPt (h (H z).1, h (H z).2), vertical))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hGw : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |(G q).1| ≤ 10 ∧ |(G q).2| ≤ 10)
    (c c' : Fin P.count → ℕ) (F : WRT.PointFilling (P.recolour c'))
    (t : WRT.PointFilling.Test (P.recolour c)) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂)
    {γ : Fin P.count → Type} {N M : ∀ i, γ i → ℕ} {b : ∀ i z, Fin (N i z) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i z, Fin (M i z) → ℝ × ℝ → ℝ × ℝ} {S₀ Z R : ∀ i, γ i → Set (ℝ × ℝ)}
    (hpic : ∀ i z, IsFlatPicture (c i) (c' i) (S₀ i z) (b i z) (a i z))
    (hedge : ∀ i z, ∀ w ∈ S₀ i z, |w.2| ≤ 43 / 2 ∨
      w ∈ strandLines (c i) (Icc (-24) (-21)) ∪ strandLines (c' i) (Icc 21 24))
    (hin : ∀ i z, {w ∈ S₀ i z | w.2 ∈ range h} =
      (fun w : ℝ × ℝ => (h w.1, h w.2)) '' (sectorMap '' Z i z) ∪ G '' R i z)
    (hR : ∀ i z, ∀ q ∈ R i z, |q.1| ≤ 1)
    (hout : ∀ i z, {w ∈ S₀ i z | w.2 ∉ range h} =
      {w ∈ strandLines (c i) (Icc (-24) (-2)) ∪ strandLines (c' i) (Icc 9 24) | w.2 ∉ range h})
    {s : ∀ i, γ i → Finset ℝ} (hs : ∀ i z, ∀ u ∈ s i z, |u| < 3 / 4)
    {k : (∀ i, γ i) → ℕ} {b₀ : ∀ ς, Fin (k ς) → ℝ × ℝ → (cylinder S.surface).carrier}
    {W₀ : (∀ i, γ i) → (cylinder S.surface).carrier → Space}
    (hb₀ : ∀ ς, Skein.IsBandFamily (𝓡∂ (2 + 1)) (b₀ ς))
    (hi₀ : ∀ ς j u v, |v| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ ς j (u, v)))
    (hW₀ : ∀ ς j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ ς j) u (W₀ ς))
    (hcore : ∀ ς,
      (fun x => (⟨x, W₀ ς x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)) ''
          coreSet (b₀ ς) =
        ⋃ i, framed (𝓡∂ (2 + 1)) (Φ i ∘ slabMap G) '' ⋃ u ∈ s i (ς i), meridianAt u)
    (hd : ∀ ς i, Disjoint (Skein.bandSet (b₀ ς))
      (pictureChart P (θ i) i '' (Skein.bandSet (b i (ς i)) ∪ Skein.arcSet (a i (ς i))))) :
    ∃ (Φ' : Fin P.count → Space → X.toBordismB.toOther.carrier)
      (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (L : (∀ i, γ i) → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
        (Φ' i)) ∧
      (Pairwise fun i j => Disjoint (range (Φ' i)) (range (Φ' j))) ∧
      (∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ' i))) ∧
      (∀ ς, (L ς).support = O ∪ ⋃ i,
        (framed (Canon.collarModel 2) (Φ' i ∘ slabMap sectorMap) '' planarLift (Z i (ς i)) ∪
          framed (Canon.collarModel 2) (Φ' i ∘ slabMap G) ''
            (planarLift (R i (ς i)) ∪ ⋃ u ∈ s i (ς i), meridianAt u))) ∧
      ∀ ς, WRT.IsSwept X (L ς) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (Skein.bandSet (b₀ ς) ∪
        ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i (ς i)) ∪ Skein.arcSet (a i (ς i))))) ∪
          g₂ '' t.2.2.1) := by
  classical
  -- the coordinates of the cylinder
  set φ : Fin P.count → Space → (cylinder S.surface).carrier := fun i => Φ i ∘ slabMap id
  have hφ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ φ i) := fun i =>
    isPositiveEmbedding_slabMap_id.comp (hΦ i).2.1 (hΦ i).1.injective
      (hΦ i).isOrientationPreserving
  have hφflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      φ i (flatPt z) = pictureChart P (θ i) i z := fun i z hz => by
    show Φ i (slabMap id (flatPt z)) = _
    rw [slabMap_flatPt]
    exact hflat i z hz
  obtain ⟨O₅, V, hO₅, hV, hlink⟩ := exists_throughLinks P hθ hφ
    (fun i j hij => (hΦd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    (fun i p => hΦI i _) hφflat c c' F t WZ hj hg
  set Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
    X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
  have hΨi : Injective Ψ := X.toBordismB.toOtherDiffeomorph.injective.comp
    (hg.1.injective_left.comp hj.1.injective_right)
  have hΨs : ContMDiff (𝓡∂ (2 + 1)) (Canon.collarModel 2) ∞ Ψ :=
    X.toBordismB.toOtherDiffeomorph.contMDiff.comp
      (hg.1.contMDiff_left.comp hj.1.contMDiff_right)
  have hΨp : ∀ i, IsPositiveEmbedding (I := Canon.collarModel 2)
      X.toBordismB.toOther.orientation (Ψ ∘ Φ i) := fun i =>
    (isPositiveEmbedding_through hj.1 hg.1 (hΦ i) (hΦI i)).2
  have hΦs : ∀ i, ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) := fun i => by
    refine ((cylinder S.surface).toOtherDiffeomorph.symm.contMDiff.comp (hΦ i).2.1).congr
      fun p => ?_
    exact ((cylinder S.surface).toOtherDiffeomorph.symm_apply_apply (Φ i p)).symm
  -- the framed point over a point of the window
  set gr : Fin P.count → ℝ × ℝ →
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier :=
    fun i w => ⟨Ψ (pictureChart P (θ i) i w), V (Ψ (pictureChart P (θ i) i w))⟩
  set Φ' : Fin P.count → Space → X.toBordismB.toOther.carrier := fun i => (Ψ ∘ Φ i) ∘ Γ
  have hlift : ∀ i (H : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ H → ∀ A : Set (ℝ × ℝ),
      (∀ w ∈ A, (h (H w).1, h (H w).2) ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-11 : ℝ) 11) →
      framed (Canon.collarModel 2) (Φ' i ∘ slabMap H) '' planarLift A =
        gr i '' ((fun w : ℝ × ℝ => (h w.1, h w.2)) '' (H '' A)) := by
    intro i H hH A hA
    have key : ∀ w ∈ A, framed (Canon.collarModel 2) (Φ' i ∘ slabMap H) (flatPt w, vertical) =
        gr i (h (H w).1, h (H w).2) := fun w hw => by
      obtain ⟨h1, h2⟩ := hA w hw
      have hz : ((h (H w).1, h (H w).2) : ℝ × ℝ) ∈
          Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) :=
        ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
      have hz' : ((h (H w).1, h (H w).2) : ℝ × ℝ) ∈
          Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22 :=
        ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
      have e : framed (Canon.collarModel 2) (Φ' i ∘ slabMap H) (flatPt w, vertical) =
          framed (Canon.collarModel 2) ((Ψ ∘ Φ i) ∘ slabMap id)
            (flatPt (h (H w).1, h (H w).2), vertical) :=
        (tangentMap_comp_at (f := Γ ∘ slabMap H) _ ((hΨp i).2.1.mdifferentiableAt (by simp))
          ((hΓ.2.1.comp (contDiff_slabMap hH).contMDiff).mdifferentiableAt (by simp))).trans
          ((congrArg (tangentMap (𝓡 3) (Canon.collarModel 2) (Ψ ∘ Φ i)) (hΓv H hH w)).trans
            (tangentMap_comp_at (f := slabMap id) _ ((hΨp i).2.1.mdifferentiableAt (by simp))
              ((contDiff_slabMap contDiff_id).contMDiff.mdifferentiableAt (by simp))).symm)
      refine e.trans (TotalSpace.ext (congrArg Ψ (hφflat i _ hz')) (heq_of_eq ?_))
      exact (hV i _ hz).symm.trans (congrArg (fun x => V (Ψ x)) (hφflat i _ hz'))
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, (key w hw).symm⟩
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, mem_planarLift_iff.2 ⟨w, hw, rfl⟩, key w hw⟩
  -- the meridians are kept by the squeeze
  have hmer : ∀ i q, q.1 ∈ modelBox → framed (Canon.collarModel 2) (Φ' i ∘ slabMap G) q =
      tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ
        (framed (𝓡∂ (2 + 1)) (Φ i ∘ slabMap G) q) := by
    intro i q hq
    have he : Φ' i ∘ slabMap G =ᶠ[𝓝 q.1] Ψ ∘ (Φ i ∘ slabMap G) := by
      filter_upwards [isOpen_modelBox.mem_nhds hq] with p hp
      obtain ⟨g1, g2⟩ := hGw (p 0, p 1) (hp 0).le
      obtain ⟨l, u⟩ := abs_lt.1 (hp 2)
      show Ψ (Φ i (Γ (slabMap G p))) = Ψ (Φ i (slabMap G p))
      rw [hΓ0 (slabMap G p) (by simpa using g1) (by simpa using g2)
        (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)]
    refine Eq.trans ?_ (tangentMap_comp_at (f := Φ i ∘ slabMap G) _
      (hΨs.mdifferentiableAt (by simp))
      (((hΦs i).comp (contDiff_slabMap hG).contMDiff).mdifferentiableAt (by simp)))
    exact TotalSpace.ext he.eq_of_nhds (heq_of_eq (congrArg
      (fun D : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => D q.2)
      he.mfderiv_eq))
  -- the links
  have hL : ∀ ς : ∀ i, γ i, ∃ L : Canon.FramedLink (Canon.collarModel 2)
      X.toBordismB.toOther.carrier, _ := fun ς =>
    hlink (fun i => hpic i (ς i)) (fun i => hedge i (ς i)) (hb₀ ς) (hi₀ ς) (hW₀ ς) (hd ς)
  choose L hswept hsupp using hL
  refine ⟨Φ', O₅ ∪ ⋃ i, gr i ''
    {w ∈ strandLines (c i) (Icc (-24) (-2)) ∪ strandLines (c' i) (Icc 9 24) | w.2 ∉ range h}, L,
    fun i => hΓ.comp (hΨp i).2.1 (hΨp i).1.injective (hΨp i).isOrientationPreserving,
    fun i j hij => ?_, fun i => ?_, fun ς => ?_, hswept⟩
  · show Disjoint (range (Φ' i)) (range (Φ' j))
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact (hΦd hij.symm).notMem_of_mem_left (mem_range_self (Γ p')) ⟨Γ p, (hΨi e).symm⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz | hz, rfl⟩ ⟨p, e⟩
    · exact hO₅ z.proj ⟨z, hz, rfl⟩ _ (hΦI i (Γ p)) e.symm
    · obtain ⟨j, w, ⟨hw, hwh⟩, rfl⟩ := mem_iUnion.1 hz
      have hwin : w ∈ pictureWindow := by
        rcases hw with ⟨hv, r, hr⟩ | ⟨hv, r, hr⟩
        · exact ⟨hr ▸ strandPlace_mem r (by norm_num),
            hv.1, hv.2.trans (by norm_num)⟩
        · exact ⟨hr ▸ strandPlace_mem r (by norm_num),
            le_trans (by norm_num) hv.1, hv.2⟩
      obtain ⟨rfl, -, -, hlev⟩ := hpt j i w hwin (Γ p) (hΨi e)
      obtain ⟨x, hx⟩ := hΓ1 p
      obtain ⟨l, u⟩ := abs_lt.1 (hb x)
      rw [← hθτ i (Γ p 1) ⟨by linarith, by linarith⟩] at hlev
      exact hwh ⟨x, hx.trans ((hθ i).bounds.2.2.1.injOn hwin.2
        ⟨by linarith, by linarith⟩ hlev).symm⟩
  · have hsplit : ∀ i, gr i '' S₀ i (ς i) =
        framed (Canon.collarModel 2) (Φ' i ∘ slabMap sectorMap) '' planarLift (Z i (ς i)) ∪
          framed (Canon.collarModel 2) (Φ' i ∘ slabMap G) '' planarLift (R i (ς i)) ∪
          gr i '' {w ∈ strandLines (c i) (Icc (-24) (-2)) ∪ strandLines (c' i) (Icc 9 24) |
            w.2 ∉ range h} := by
      intro i
      have hwin : ∀ w ∈ {w ∈ S₀ i (ς i) | w.2 ∈ range h},
          w ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-11 : ℝ) 11 := fun w hw => by
        obtain ⟨x, hx⟩ := hw.2
        exact ⟨((hpic i (ς i)).subset_window ((hpic i (ς i)).core_subset hw.1)).1,
          hx ▸ (abs_le.1 (hb x).le)⟩
      rw [hin] at hwin
      have hfix : ∀ q ∈ R i (ς i), (h (G q).1, h (G q).2) = G q := fun q hq => by
        obtain ⟨g1, g2⟩ := hGw q (hR _ _ q hq)
        rw [hh _ g1, hh _ g2]
      rw [hlift i sectorMap (by unfold sectorMap; fun_prop) _
          (fun w hw => hwin _ (Or.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩)),
        hlift i G hG _ (fun w hw => by rw [hfix w hw]; exact hwin _ (Or.inr ⟨w, hw, rfl⟩)),
        ← image_union, ← image_union]
      refine congrArg (gr i '' ·) ?_
      rw [← hout i (ς i), image_image _ G, image_congr hfix, ← hin]
      ext w
      simp only [mem_union, mem_ofPred_eq]
      tauto
    have hmerid : ∀ i, tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ ''
        (framed (𝓡∂ (2 + 1)) (Φ i ∘ slabMap G) '' ⋃ u ∈ s i (ς i), meridianAt u) =
        framed (Canon.collarModel 2) (Φ' i ∘ slabMap G) '' ⋃ u ∈ s i (ς i), meridianAt u := by
      intro i
      rw [image_image]
      refine image_congr fun q hq => (hmer i q ?_).symm
      obtain ⟨u, hu, hq⟩ := mem_iUnion₂.1 hq
      exact Canon.Skein.Encircling.mem_modelBox_of_mem_meridianAt
        ((hs _ _ u hu).trans (by norm_num)) hq
    rw [hsupp ς, image_iUnion (f := Ψ), image_iUnion, hcore ς, image_iUnion]
    simp only [hmerid, image_union]
    have hgr : ∀ i, (fun z => (⟨z, V z⟩ :
        TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
          (Ψ '' (pictureChart P (θ i) i '' S₀ i (ς i))) = gr i '' S₀ i (ς i) := fun i => by
      rw [image_image, image_image]
    simp only [hgr, hsplit, iUnion_union_distrib]
    ac_rfl

end Links

end GilmerMasbaum

end

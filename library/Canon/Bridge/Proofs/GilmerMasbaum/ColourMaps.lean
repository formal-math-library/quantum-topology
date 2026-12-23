/-
The maps of all colourings of banded points into the space of one surface with more handles.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CutTangles
import Canon.Bridge.Proofs.GilmerMasbaum.SectorChart
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCut
import Canon.Bridge.Proofs.GilmerMasbaum.SectorModel
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Lollipops
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickChoice

/-!
# Maps from all colourings of banded points

The cylinder over a surface with banded points is cut along the standard surface with one more
handle for each point.  Lollipops below and above the holes and sticks in the cylinder, whose
pictures turn back unless they are straight, give for all colourings with loops the maps into the
space of that surface which the basis of the banded points asks for.

## Main results

* `WRT.PointFilling.exists_colourMaps`: the maps of all colourings.
-/

noncomputable section

open Set Function Module Bundle BordismB
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace WRT.PointFilling

open PointStateSpace BandedPoints
open GilmerMasbaum (lowerSet upperSet stickSet IsFlatPicture IsPictureTrack IsPictureLevels
  pictureChart)

variable {m : ℕ} {A : ℂˣ} {δ : ℂ} {S : ExtendedSurface}

/-- **The maps of all colourings**: the fillings of every colouring with loops map into the space
of the standard surface with a handle more for each point, such that tests of a colouring are
recovered there and do not see the other colourings. -/
theorem exists_colourMaps (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue (2 * m + 1) A W (θ W))
    (P : BandedPoints S) (g : ℕ)
    (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) :
    ∃ (Λ : ∀ x : LoopColouring m P.count, (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ]
        Canon.bhmvSpace θ (GilmerMasbaum.cutSurface (g + P.count)).toOther)
      (act : ∀ x : LoopColouring m P.count, (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ]
        PointFilling (P.withColouring x) →₀ ℂ),
      (∀ x a, mkLinear (2 * m + 1) A (P.withColouring x) (act x a) =
        mkLinear (2 * m + 1) A (P.withColouring x) a) ∧
      ∀ y (t : Test (P.withColouring y)),
        ∃ (ev : Canon.bhmvSpace θ (GilmerMasbaum.cutSurface (g + P.count)).toOther →ₗ[ℂ] ℂ)
          (r : ℂ), r ≠ 0 ∧ (∀ a, ev (Λ y a) = r * testEval (2 * m + 1) A t (act y a)) ∧
            ∀ x ≠ y, ∀ a, ev (Λ x a) = 0 := by
  classical
  have hlam : (3 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  have hp : 3 ≤ 2 * m + 1 := by omega
  -- the model and the pieces in the plane
  obtain ⟨D, C, i₁, i₂, Φ, τ, a, b, hDC, -, -, -, hΦ, hΦd, hΦI, hCside, hDside, hτ, hline, hpoint,
    hstem⟩ := GilmerMasbaum.exists_sectorModel P g e he hlam (d := 1 / 20) (by norm_num)
  obtain ⟨G, ε, B, hB⟩ := exists_sectorBoxes
  obtain ⟨T₁, hT₁⟩ := GilmerMasbaum.exists_lowerTangles
  obtain ⟨T₂, hT₂⟩ := GilmerMasbaum.exists_upperTangles
  choose W N M bW aW hWT hW' hWstick using GilmerMasbaum.exists_stickPicture
  let σ : ℕ → Finset ℝ := fun i => (Finset.range i).image fun j : ℕ => 1 / ((j : ℝ) + 2)
  have hσ : ∀ i ≤ (sectorPolynomial A m).natDegree, (σ i).card = i ∧ ∀ t ∈ σ i, |t| < 3 / 4 :=
    fun i _ => by
    refine ⟨?_, fun t ht => ?_⟩
    · rw [Finset.card_image_of_injective _ fun j j' h => by simpa using h, Finset.card_range]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      linarith
  -- the pieces in the cylinder
  obtain ⟨θl, κ, hθl, -, TD, TC, hTD, hTC, hV, hdiag, hoff⟩ := exists_sectorTangles P hDC le_rfl
    (fun i => (hΦ i).2.2.2) hΦd hΦI hCside hDside hτ hline hpoint hstem B
    (fun a b j => (hB a b j).1)
    (fun e c Q => (hT₁ e c Q).1) (fun e c Q => (hT₁ e c Q).2.2.2) (fun e c Q => (hT₁ e c Q).2.2.1)
    (fun e c R => (hT₂ e c R).1) (fun e c R => (hT₂ e c R).2.2.2) (fun e c R => (hT₂ e c R).2.2.1)
    (fun c _ v => hW' c v) (fun c hc v => (hWstick c v hc).1) hσ
  have hT₁' : ∀ e c Q, ∀ w ∈ T₁ e c Q, |w.1 - 3| < 2 := fun e c Q w hw =>
    ((hT₁ e c Q).2.1 w hw).trans (by norm_num)
  have hT₂' : ∀ e c R, ∀ w ∈ T₂ e c R, |w.1 - 3| < 2 := fun e c R w hw =>
    ((hT₂ e c R).2.1 w hw).trans (by norm_num)
  refine exists_sectorCutMaps hm hA (δ := -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) rfl hθ hDC P hlam B
    (k₁ := fun _ _ _ => 0) (k₂ := fun _ _ _ => 0) (kW := fun _ _ => 0)
    (fun e c Q => (hT₁ e c Q).1) hT₁' (fun e c R => (hT₂ e c R).1) hT₂' hWT
    (fun c v w hw => (hW' c v w hw).1) hσ TD TC _
    (fun x l F WD e₁ e₂ h => F.2.2.2.exists_framedLink_union h.1 (hTD x l))
    (fun x l t CN l₁ l₂ h => (hTC x l).exists_framedLink_union h.1 t.2.2.2) hV
    (fun x F WZ j₁ j₂ h => ?_) hdiag hoff
  -- the straight sticks keep the vector and the others turn back
  set v₀ : ∀ i, PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ) := fun i => PlanarMatching.id _
  have hev : ∀ i, Even (x.2.1 i : ℕ) := fun i => (x.2.2 i).1
  have hcol : ∀ i, (x.2.1 i : ℕ) ≤ 2 * m - 1 := fun i => Nat.lt_succ_iff.1 (x.2.1 i).isLt
  rw [Finset.sum_eq_single v₀ (fun v _ hv => ?_) fun hv => absurd (Finset.mem_univ _) hv]
  · rw [Finset.prod_eq_one fun i _ => by
      rw [stickWeight_id hm hA rfl (hcol i), pow_zero, inv_one], one_smul]
    refine mk_cylinder_eq hp hA F h _ (congrArg (fun Y => j₁ '' F.2.2.1 ∪ j₂ '' Y) ?_)
    refine Eq.trans ?_ (GilmerMasbaum.iUnion_straightPictures (P.withColouring x) hθl)
    refine iUnion_congr fun i => congrArg (pictureChart P (θl i) i '' ·) ?_
    exact (hWstick _ (v₀ i) (hev i)).2.1 rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    obtain ⟨k, k', hk, hconn, hsub⟩ := (hWstick _ (v i) (hev i)).2.2 hi
    refine smul_eq_zero_of_right _ ?_
    exact GilmerMasbaum.mk_pictures_eq_zero (P := P.withColouring x)
      (S₀ := fun l => stickSet _ (W _ (v l))) hp hA hθl (fun l => (hWstick _ (v l) (hev l)).1) hk
      (by norm_num) hsub hconn h _ rfl

end WRT.PointFilling

end

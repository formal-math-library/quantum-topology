import Canon.HigherFusion.Ribbon.Proofs.BeadZones
import Canon.HigherFusion.Ribbon.Proofs.FramedFibration

/-!
# Spread tubes with beads around tangles with beads

A tangle with beads over a simplex of parameters, with spread tubes with beads around it on the
faces, has one around it extending them: taking the tangle with beads of a spread tube with beads
and a tangle is a trivial fibration.

## Main results

* `HigherFusion.exists_beadAlignedSimplex_faces`: the fillers.
* `HigherFusion.rlp_beadAlignedToTangle`: the trivial fibration.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

variable {S : Type} {c : ℕ} {J : Cell}

/-- A spread tube with beads and a framed tangle with beads give the tangle with beads when
colours and heights agree on the curves. -/
theorem BeadAlignedSimplex.toBeadTangle_eq {p : ℕ} (b : BeadAlignedSimplex S c J p)
    (y : BeadTangleSimplex S c J p)
    (hf : b.toFramedAlignedSimplex.toFramedTangle = y.toFramedTangleSimplex)
    (he : ∀ z ∈ y.toFramedTangleSimplex.toTangleSimplex.points,
      b.colour z = y.colour z ∧ b.height z = y.height z) : b.toBeadTangle = y := by
  have hM : b.toFramedAlignedSimplex.toAlignedSimplex.toTangle.points =
      y.toFramedTangleSimplex.toTangleSimplex.points :=
    congrArg (fun e => e.toTangleSimplex.points) hf
  refine BeadTangleSimplex.ext' hf (funext fun z => ?_) (funext fun z => ?_)
  · show colourOn b.toFramedAlignedSimplex.toAlignedSimplex.toTangle.points b.colour z = y.colour z
    rw [hM]
    by_cases hz : z ∈ y.toFramedTangleSimplex.toTangleSimplex.points
    · exact (colourOn_of_mem _ hz).trans (he z hz).1
    · exact (colourOn_of_notMem _ hz).trans (y.isBead.colour_eq_none hz).symm
  · show b.toFramedAlignedSimplex.toAlignedSimplex.toTangle.points.indicator b.height z =
      y.height z
    rw [hM]
    by_cases hz : z ∈ y.toFramedTangleSimplex.toTangleSimplex.points
    · exact (indicator_of_mem hz _).trans (he z hz).2
    · exact (indicator_of_notMem hz _).trans (y.isBead.height_eq_zero z hz).symm

/-- A tangle with beads over a point has a spread tube with beads. -/
theorem exists_beadAlignedSimplex_zero (y : BeadTangleSimplex S c J 0) :
    ∃ b : BeadAlignedSimplex S c J 0, b.toBeadTangle = y := by
  obtain ⟨a₀, ha₀⟩ := exists_alignedSimplex_zero (J := J) y.toFramedTangleSimplex.toTangleSimplex
  obtain ⟨a, ha, -⟩ := exists_framedAligned_filler y.toFramedTangleSimplex a₀ ha₀ (S := ∅)
    isClosed_empty 0 continuousOn_const (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) fun _ _ h => h.elim
  obtain ⟨yf, hrot, col, hgt, hbead⟩ := y
  simp only at ha
  subst ha
  have h1 : ∀ (j : Fin (0 + 1)) (s : ExtSimplex 0), s.1 j ≠ 0 := fun j s h => by
    have := s.2
    rw [Fin.sum_univ_one, ← Subsingleton.elim (α := Fin 1) j 0, h] at this
    exact zero_ne_one this
  let d : BeadFaceData c a col hgt :=
    { U := fun _ => ∅
      colour := fun _ _ => none
      height := fun _ _ => 0
      rate := fun _ _ _ => 0
      isOpen := fun _ => isOpen_empty
      mem_iff := fun j z hz => absurd hz (h1 j z.2)
      isSome_iff := fun j z hz => absurd hz (h1 j z.2)
      colour_eventually := fun _ _ hz => hz.elim
      height_eq_zero := fun j z hz => absurd hz (h1 j z.2)
      smooth_height := fun _ => contDiffOn_const
      smooth_rate := fun _ => contDiff_const
      agree := fun i _ z hz => absurd hz (h1 i z.2)
      rate_agree := fun i _ s hs => absurd hs (h1 i s)
      on_points := fun j z _ hz => absurd hz (h1 j z.2)
      zone := fun j z hz => absurd hz (h1 j z.2) }
  obtain ⟨b, hb, hbM, -, -⟩ := d.exists_filler hbead hrot
  exact ⟨b, b.toBeadTangle_eq _ hb hbM⟩

/-- A tangle with beads over a simplex has a spread tube with beads with given compatible
faces. -/
theorem exists_beadAlignedSimplex_faces {n : ℕ} (y : BeadTangleSimplex S c J (n + 1))
    (x : Fin (n + 2) → BeadAlignedSimplex S c J n)
    (hx : ∀ j, (x j).toBeadTangle = y.restrict (SimplexCategory.δ j).toOrderHom)
    (hcompat : ∀ i j m (f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (x i).restrict f.toOrderHom = (x j).restrict g.toOrderHom) :
    ∃ b : BeadAlignedSimplex S c J (n + 1),
      b.toBeadTangle = y ∧ ∀ j, b.restrict (SimplexCategory.δ j).toOrderHom = x j := by
  obtain ⟨a, ha, hax⟩ := exists_framedAlignedSimplex_faces y.toFramedTangleSimplex
    (fun j => (x j).toFramedAlignedSimplex)
    (fun j => congrArg BeadTangleSimplex.toFramedTangleSimplex (hx j))
    fun i j m f g h => congrArg BeadAlignedSimplex.toFramedAlignedSimplex (hcompat i j m f g h)
  obtain ⟨yf, hrot, col, hgt, hbead⟩ := y
  simp only at ha
  subst ha
  let K := J.restrictParam a.param
  -- the tube over the hyperplanes
  have hWj : ∀ j z, z.2.1 j = 0 → (z ∈ a.W ↔ faceBack j z ∈ (x j).W) := fun j z hz => by
    have h : (overParam j.succAbove (faceBack j z) ∈ a.W) ↔ faceBack j z ∈ (x j).W :=
      Set.ext_iff.1 (congrArg (fun b => b.toSpreadSimplex.W) (hax j)) (faceBack j z)
    rwa [overParam_faceBack j hz] at h
  have hφj : ∀ j z, z.2.1 j = 0 → a.φ z = (x j).φ (faceBack j z) := fun j z hz => by
    have h : a.φ (overParam j.succAbove (faceBack j z)) = (x j).φ (faceBack j z) :=
      congrFun (congrArg (fun b => b.toSpreadSimplex.φ) (hax j)) (faceBack j z)
    rwa [overParam_faceBack j hz] at h
  have hδj : ∀ j z, z.2.1 j = 0 → a.δ z = (x j).δ (faceBack j z) := fun j z hz => by
    have h : a.δ (overParam j.succAbove (faceBack j z)) = (x j).δ (faceBack j z) :=
      congrFun (congrArg (fun b => b.toSpreadSimplex.δ) (hax j)) (faceBack j z)
    rwa [overParam_faceBack j hz] at h
  have hθ : ∀ j, (x j).param = a.param.comp (SimplexCategory.δ j).toOrderHom := fun j =>
    (congrArg (fun b => b.toSpreadSimplex.param) (hax j)).symm
  have hy : ∀ j z, z ∈ a.toAlignedSimplex.toTangle.points → z.2.1 j = 0 →
      (x j).colour (faceBack j z) = col z ∧ (x j).height (faceBack j z) = hgt z := by
    intro j z hz hj
    have hz' : overParam j.succAbove (faceBack j z) = z := overParam_faceBack j hj
    have hu : faceBack j z ∈
        (x j).toFramedAlignedSimplex.toAlignedSimplex.toTangle.points := by
      show ((0, faceBack j z) : Total 0 3 n) ∈ (x j).tangle.M
      rw [show (x j).tangle = a.tangle.spatial j.succAbove from
        (congrArg (fun b => b.tangle) (hax j)).symm]
      show ((0, overParam j.succAbove (faceBack j z)) : Total 0 3 (n + 1)) ∈ a.tangle.M
      rw [hz']
      exact hz
    have hc : colourOn _ (x j).colour (faceBack j z) =
        col (overParam j.succAbove (faceBack j z)) :=
      congrFun (congrArg BeadTangleSimplex.colour (hx j)) (faceBack j z)
    have hh : Set.indicator _ (x j).height (faceBack j z) =
        hgt (overParam j.succAbove (faceBack j z)) :=
      congrFun (congrArg BeadTangleSimplex.height (hx j)) (faceBack j z)
    rw [colourOn_of_mem _ hu, hz'] at hc
    rw [indicator_of_mem hu, hz'] at hh
    exact ⟨hc, hh⟩
  let rate : Fin (n + 2) → ℝ → ExtSimplex (n + 1) → ℝ := fun j t s =>
    (x j).zoneRate t (ExtSimplex.map (Function.invFun j.succAbove) s)
  have hzone : ∀ j z, z.2.1 j = 0 → z ∈ a.W → ‖a.φ z‖ ≤ Real.exp (a.δ z) → ∀ i < c,
      abs ((x j).height (faceBack j z) - ((i : ℝ) + 1 / 2)) ≤ zoneWidth (zoneAt K (rate j) z) →
      ¬ K.InSlab 2 z ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        0 < sliceDeriv (x j).height (faceBack j z)
          (rowCross (sliceDeriv a.φ z - (t • sliceDeriv a.δ z).smulRight (a.φ z))) := by
    intro j z hj hz hle i hi hzone
    have hu : overParam j.succAbove (faceBack j z) = z := overParam_faceBack j hj
    have key : ∀ θ, θ = a.param.comp (SimplexCategory.δ j).toOrderHom →
        endHeight (J.restrictParam θ) (faceBack j z) = endHeight K z ∧
          (K.InSlab 2 z → (J.restrictParam θ).InSlab 2 (faceBack j z)) := by
      rintro θ rfl
      exact ⟨(endHeight_restrictParam_comp a.param (SimplexCategory.δ j).toOrderHom
          (faceBack j z)).trans (congrArg (endHeight K) hu),
        fun hb => (inSlab_restrictParam_comp a.param _ 2 _).2 (hu.symm ▸ hb)⟩
    obtain ⟨he, hslab⟩ := key _ (hθ j)
    obtain ⟨hs, hsl⟩ := (x j).isBeadTube.zone _ ((hWj j z hj).1 hz)
      (by rw [← hφj j z hj, ← hδj j z hj]; exact hle) i hi
      (hzone.trans_eq (congrArg (fun t => zoneWidth ((x j).zoneRate t (faceBack j z).2)) he.symm))
    refine ⟨fun hb => hs (hslab hb), fun t ht => ?_⟩
    have e₁ : sliceDeriv a.φ z = sliceDeriv (x j).φ (faceBack j z) :=
      Filter.EventuallyEq.fderiv_eq (Filter.Eventually.of_forall fun w => hφj j (w, z.2) hj)
    have e₂ : sliceDeriv a.δ z = sliceDeriv (x j).δ (faceBack j z) :=
      Filter.EventuallyEq.fderiv_eq (Filter.Eventually.of_forall fun w => hδj j (w, z.2) hj)
    rw [e₁, e₂, hφj j z hj]
    exact hsl t ht
  let d : BeadFaceData c a col hgt :=
    { U := fun j => faceBack j ⁻¹' (x j).W
      colour := fun j z => (x j).colour (faceBack j z)
      height := fun j z => (x j).height (faceBack j z)
      rate := rate
      isOpen := fun j => (x j).isSpreadTube.isOpen.preimage (continuous_overParam _)
      mem_iff := fun j z hz => (hWj j z hz).symm
      isSome_iff := fun j z hz => ((x j).isBeadTube.isSome_iff _).trans (hWj j z hz).symm
      colour_eventually := fun j z hz => ((continuous_overParam _).tendsto z).eventually
        ((x j).isBeadTube.colour_eventually _ hz)
      height_eq_zero := fun j z hj hz =>
        (x j).isBeadTube.height_eq_zero _ fun h => hz ((hWj j z hj).2 h)
      smooth_height := fun j => contDiffOn_comp_overParam _ (x j).isBeadTube.smooth_height
      smooth_rate := fun j => by
        have hα : ContDiff ℝ ∞ fun v : ℝ × (Fin (n + 2) → ℝ) =>
            (v.1, ExtSimplex.pushforward (Function.invFun j.succAbove)
              (retractToSimplex v.2).1) :=
          contDiff_fst.prodMk ((ExtSimplex.pushforward _).contDiff.comp
            ((contDiff_retractToSimplex _).comp contDiff_snd))
        convert (x j).isBeadTube.smooth_rate.comp hα using 1
        funext (v : ℝ × (Fin (n + 2) → ℝ))
        exact congrArg ((x j).zoneRate v.1)
          (retractToSimplex_val (ExtSimplex.map _ (retractToSimplex v.2))).symm
      agree := fun i j z hi hj =>
        ⟨faceBack_eq (fun k => (x k).colour) (fun i j m f g h =>
            congrFun (congrArg BeadAlignedSimplex.colour (hcompat i j m f g h))) i j z hi hj,
          faceBack_eq (fun k => (x k).height) (fun i j m f g h =>
            congrFun (congrArg BeadAlignedSimplex.height (hcompat i j m f g h))) i j z hi hj⟩
      rate_agree := fun i j s hi hj t =>
        faceBack_eq (fun k u => (x k).zoneRate t u.2) (fun i j m f g h u =>
          congrFun (congrFun (congrArg BeadAlignedSimplex.zoneRate (hcompat i j m f g h)) t) u.2)
          i j (0, s) hi hj
      on_points := fun j z hz hj => hy j z hz hj
      zone := hzone }
  obtain ⟨b, hb, hbM, hbr, hbF⟩ := d.exists_filler hbead hrot
  refine ⟨b, b.toBeadTangle_eq _ hb hbM, fun j => ?_⟩
  have hS : ∀ u : SpacePoint n, (overParam j.succAbove u).2.1 j = 0 :=
    overParam_succAbove_apply_self j
  have hfb : ∀ u : SpacePoint n, faceBack j (overParam j.succAbove u) = u :=
    faceBack_overParam j
  refine BeadAlignedSimplex.ext' ((FramedAlignedSimplex.ext'
    (AlignedSimplex.ext' (SpreadSimplex.ext' ?_ (Set.ext fun u => (hbF j _ (hS u)).1)
      (funext fun u => (hbF j _ (hS u)).2.1) (funext fun u => (hbF j _ (hS u)).2.2.1)) ?_) ?_
      (funext fun u => (hbF j _ (hS u)).2.2.2.1)).trans (hax j))
    (funext fun u => ?_) (funext fun u => ?_) (funext fun t => funext fun s => ?_)
  · exact congrArg (fun θ : Fin (n + 2) →o Fin (J.dim + 1) =>
      θ.comp (SimplexCategory.δ j).toOrderHom) (congrArg (fun e => e.toTangleSimplex.param) hb)
  · exact congrArg (fun τ : OrientedTangSimplex J.len (n + 1) =>
      τ.spatial (SimplexCategory.δ j).toOrderHom)
        (congrArg (fun e => e.toTangleSimplex.tangle) hb)
  · exact congrArg (rotOver _) (congrArg (fun e : FramedTangleSimplex J (n + 1) => e.rot) hb)
  · exact ((hbF j _ (hS u)).2.2.2.2.1).trans (congrArg (x j).colour (hfb u))
  · exact ((hbF j _ (hS u)).2.2.2.2.2).trans (congrArg (x j).height (hfb u))
  · refine (hbr j _ (ExtSimplex.map_succAbove_val_self j s) t).trans ?_
    exact congrArg ((x j).zoneRate t) (ExtSimplex.faceProj_map j s)

variable (S c J)

/-- **Spread tubes with beads and tangles over tangles with beads form a trivial fibration.** -/
theorem rlp_beadAlignedToTangle :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (beadAlignedToTangle S c J) :=
  rlp_monomorphisms_of_faces _ exists_beadAlignedSimplex_zero fun _ y x hx hcompat =>
    exists_beadAlignedSimplex_faces y x hx hcompat

end HigherFusion

end

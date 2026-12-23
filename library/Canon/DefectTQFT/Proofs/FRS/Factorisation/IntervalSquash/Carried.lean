/-
Fillings with networks of a sheet and of the sheet cut along an interval with matched collars.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Collars
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.DefectTQFT.Proofs.FRS.Half.Strips

/-!
# Matched fillings with networks along an interval

Networks fitted to the connecting manifolds adapted to the two collars are drawn in a pair of
fillings matched by the squash.  The part of the collar over the centres of the caps below a depth
is read as the segments under the poles, run at the speed of the collar.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_carried_fillings`: the fillings.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.image_outCollar_centres`: the segments.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

namespace IntervalCut.IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- **Matched fillings carry the networks.**  Networks fitted to the connecting manifolds adapted
to the two collars are read from graphs in a pair matched by the squash. -/
theorem exists_carried_fillings (hH : Y.IsFoldedData θ e D D' P glue)
    (hoff : ∀ p, X.bulkPt p ∉ f '' closedBand c) (cX : BoundaryCollar X.carrier)
    (cY : BoundaryCollar Y.sheet.carrier) {ν : ℝ} (hν : 0 < ν)
    (hpole : ∀ b, ∃ q, ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      cY.point u q = Y.cap b (0, side b * (1 - ν * u)))
    (hcc : ∀ i, ∃ q₀, cX.point 0 q₀ = X.bdryPt i ∧ ∀ᶠ q in 𝓝 q₀, ∃ q', ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      cX.point u q ∉ f '' closedBand c ∧ cY.point u q' = Y.rest (cX.point u q) ∧
        D'.height (Y.rest (cX.point u q)) = D.height (cX.point u q))
    (NX : Network X) (NY : Network Y.sheet)
    (hX : ∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) j ρ δ,
      D.IsConnectingManifold W j → IsAdaptedTo D W j cX ρ δ → IsFitted D W j NX)
    (hY : ∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface) j ρ δ,
      D'.IsConnectingManifold W j → IsAdaptedTo D' W j cY ρ δ → IsFitted D' W j NY) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (j : W.carrier → X.carrier × ℝ)
      (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W)
      (W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface)
      (j' : W'.carrier → Y.sheet.carrier × ℝ)
      (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := D'.surface) W') (ρ δ : ℝ),
      (D.IsConnectingManifold W j ∧ readFigure j G.figure =
        (NX.strandFigure D.height, NX.couponFigure)) ∧
      (D'.IsConnectingManifold W' j' ∧ readFigure j' G'.figure =
        (NY.strandFigure D'.height, NY.couponFigure)) ∧
      0 < ν * ρ ∧ 0 < δ ∧ Y.IsCapVertical κ' W' j' (ν * ρ) δ ∧
      ∀ p ∈ D.surface.marks, ∀ᶠ y in 𝓝 p.pt, ∀ s ∉ P.openCaps, glue s = y → ∀ σ ∈ Icc 0 δ,
        Y.squashRegion S κ κ' m (j' (W'.outCollar (halfLineMk σ, s))) =
          j (W.outCollar (halfLineMk σ, y)) := by
  obtain ⟨W, j, W', j', ρ, δ, hW, hW', had, had', hvert, hmatch⟩ :=
    hd.exists_matched_fillings hH hoff cX cY hν hpole hcc
  obtain ⟨G, hG, hG₂⟩ := (hX W j ρ δ hW had).exists_graph hW
  obtain ⟨G', hG', hG₂'⟩ := (hY W' j' ρ δ hW' had').exists_graph hW'
  exact ⟨W, j, G, W', j', G', ρ, δ, ⟨hW, Prod.ext hG hG₂⟩, ⟨hW', Prod.ext hG' hG₂'⟩,
    mul_pos hν had.speed_pos, had.depth_pos, hvert, hmatch⟩

/-- **The collar over the centres is read as the segments under the poles.** -/
theorem image_outCollar_centres (hH : Y.IsFoldedData θ e D D' P glue)
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {j' : W'.carrier → Y.sheet.carrier × ℝ} {ν δ : ℝ} (hvert : Y.IsCapVertical κ' W' j' ν δ)
    {s : ℝ} (hs : s ≤ δ) (hν : 0 ≤ ν) (hνs : ν * s ≤ 1) :
    j' '' (W'.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}) =
      ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - ν * σ)), (0 : ℝ))) '' Ico 0 s := by
  have hpt : ∀ i b, ∀ σ ∈ Ico (0 : ℝ) s, j' (W'.outCollar (halfLineMk σ, P.cap i b (pole b))) =
      (Y.cap b (0, side b * (1 - ν * σ)), 0) := fun i b σ hσ => by
    have h := hvert σ ⟨hσ.1, hσ.2.le.trans hs⟩ b 0 0 (by norm_num) (P.capCoord i b 0)
      (by simpa using hd.incl_capCoord hH i b (u := 0) (by simp))
    rw [P.capCoord_zero] at h
    rw [h, lensPoint]
    refine Prod.ext ?_ (by simp)
    show Y.cap b (flatCoord (flatPt (0, side b * (chordRadius 0 0 - ν * σ)))) = _
    rw [show chordRadius 0 0 = 1 by simp [chordRadius]]
    have hq : ((0 : ℝ), side b * (1 - ν * σ)) ∈ FlatDisc.disc := by
      have h0 := mul_nonneg hν hσ.1
      have h1 := (mul_le_mul_of_nonneg_left hσ.2.le hν).trans hνs
      show (0 : ℝ) ^ 2 + (side b * (1 - ν * σ)) ^ 2 ≤ 1
      rw [mul_pow, show side b ^ 2 = 1 by cases b <;> simp [side]]
      nlinarith
    rw [flatCoord_flatPt hq]
  refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
  · rintro ⟨-, ⟨⟨t, y⟩, ⟨ht, ⟨i, b⟩, hy⟩, rfl⟩, rfl⟩
    refine mem_iUnion.2 ⟨b, halfLineCoord t, ⟨halfLineCoord_nonneg t, ht⟩, ?_⟩
    dsimp only at hy ⊢
    rw [← hy]
    refine (hpt i b _ ⟨halfLineCoord_nonneg t, ht⟩).symm.trans ?_
    rw [halfLineMk_coord]
  · obtain ⟨b, σ, hσ, rfl⟩ := mem_iUnion.1 hw
    refine ⟨_, ⟨(halfLineMk σ, P.cap (Fin.cast hH.choose.symm 0) b (pole b)),
      ⟨(halfLineCoord_mk_of_nonneg hσ.1).trans_lt hσ.2, (_, b), rfl⟩, rfl⟩, hpt _ b σ hσ⟩

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end

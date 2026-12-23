import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisNear
import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisOpen
import Canon.CobordismGeneral.Generation.Proofs.Forms.CoordinatesNear
import Canon.CobordismGeneral.Sites.Proofs.Patches.Near

/-!
# Birth forms around a window

A patch of a window at a parameter extends to the parameters nearby.  There the rows and the other
coordinates are again coordinates near a compact set; moved along the curve on which the last time
folds they give it a fold along an axis, and an open condition on the data of the axis is kept.  So
the form of a birth is a property of parts.

## Main results

* `CobordismGeneral.Generation.IsBirthChart.exists_chart_near`, `IsBirthChart.window`.
* `CobordismGeneral.Generation.isPartProperty_birthFormPart`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m m' : ℕ} {k₀ k' : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {x : Canon.TopologicalSimplex a.len} {c : Tower.Scale 0} {j : ℕ}
  {ρ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' (SimplexCategory.mk 0)}
  {p : Fin (n + 1)} {Q : CriticalData (n + 1) → Prop}

/-- The times of the rows moved back by a shift, and the other coordinates: functions on the points
of a patch which are the coordinates at a parameter at which it has the form. -/
theorem IsBirthChart.exists_rowsBack {N N₀ : ℕ} {W : Set (Point (n + 1) 0)}
    {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N₀ → ℝ) × Coord (n + 1)}
    {F₀ : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ}
    {sh₀ : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)}
    (h : IsBirthChart p Q ρ W dom φ F₀ sh₀) {pt : Canon.TopologicalSimplex 0}
    {U : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)} (hU : IsOpen U)
    {ψ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
    (hψ : IsSmoothAlongFibres ψ U)
    (hψx : ∀ e, (e, x) ∈ U → (e, pt) ∈ dom ∧ (ψ (e, x)).2 = (φ (e, pt)).2) :
    ∃ g : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1),
      IsSmoothAlongFibres g U ∧ (∀ e, (e, x) ∈ U → g (e, x) = e) ∧
      ∀ q (i : Fin ((p : ℕ) + 1)), (p : ℕ) + 1 ≤ n + i →
        g q (i.castLE p.isLt) =
          (ψ q).2 (rowDir i) - sh₀ (g q p, pt) (i.castLE p.isLt) := by
  classical
  let L₀ : Coord (n + 1) × Coord (n + 1) →L[ℝ] Coord (n + 1) := ContinuousLinearMap.pi fun i ↦
    if hi : IsTimedCoord p i then
      (ContinuousLinearMap.proj (rowDir (⟨i, Nat.lt_succ_of_le hi.1⟩ : Fin ((p : ℕ) + 1)))).comp
        (ContinuousLinearMap.snd ℝ _ _)
    else (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let back : Coord (n + 1) → Coord (n + 1) := fun y i ↦
    if IsTimedCoord p i then y i - sh₀ (y p, pt) i else y i
  have hsh₀ : ContDiff ℝ ∞ fun X ↦ sh₀ (X, pt) :=
    contDiff_iff_contDiffAt.2 fun X ↦ h.smooth_shift.1 (X, pt) trivial
  have hback : ContDiff ℝ ∞ back := contDiff_pi.2 fun i ↦ by
    by_cases hi : IsTimedCoord p i
    · simp only [back, if_pos hi]
      exact (contDiff_apply ℝ ℝ i).sub
        ((contDiff_apply ℝ ℝ i).comp (hsh₀.comp (contDiff_apply ℝ ℝ p)))
    · simp only [back, if_neg hi]
      exact contDiff_apply ℝ ℝ i
  let g : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    back (L₀ (q.1, (ψ q).2))
  have hg : IsSmoothAlongFibres g U := IsSmoothAlongFibres.comp_contDiff (g := back) hback
    (((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
      (hψ.comp_left (ContinuousLinearMap.snd ℝ _ _))).comp_left L₀) hU
  have hback_p : ∀ y, back y p = y p := fun y ↦ by
    by_cases hi : IsTimedCoord p p
    · simp [back, if_pos hi, h.shift_axis]
    · simp [back, if_neg hi]
  have hgx : ∀ e, (e, x) ∈ U → g (e, x) = e := fun e he ↦ by
    have hL : ∀ i, L₀ (e, (ψ (e, x)).2) i =
        if IsTimedCoord p i then e i + sh₀ (e p, pt) i else e i := fun i ↦ by
      by_cases hi : IsTimedCoord p i
      · simp only [L₀, ContinuousLinearMap.pi_apply, dif_pos hi, if_pos hi,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, (hψx e he).2]
        exact h.row (e, pt) (hψx e he).1 ⟨i, Nat.lt_succ_of_le hi.1⟩ hi.2
      · simp [L₀, dif_neg hi, if_neg hi]
    have hp : L₀ (e, (ψ (e, x)).2) p = e p := by
      rw [hL p]
      split <;> simp [h.shift_axis]
    funext i
    by_cases hi : IsTimedCoord p i
    · simp [g, back, if_pos hi, hp, hL i]
    · simp [g, back, if_neg hi, hL i]
  refine ⟨g, hg, hgx, fun q i hi ↦ ?_⟩
  have hti : IsTimedCoord p (i.castLE p.isLt) := ⟨Nat.lt_succ_iff.1 i.2, hi⟩
  have hrow : L₀ (q.1, (ψ q).2) (i.castLE p.isLt) = (ψ q).2 (rowDir i) := by
    simp only [L₀, ContinuousLinearMap.pi_apply, dif_pos hti]
    rfl
  simp only [g, hback_p, back, if_pos hti, hrow]

/-- At a parameter at which a patch has the points of a chart of a birth, the data of the axis are
those of the chart. -/
theorem IsBirthChart.condition_chartAxisJet {N N₀ : ℕ} (hw : Tower.IsWindowAt σ x c j ρ)
    {W : Set (Point (n + 1) 0)} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N₀ → ℝ) × Coord (n + 1)}
    {F₀ : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ}
    {sh₀ : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)}
    (h : IsBirthChart p Q ρ W dom φ F₀ sh₀) {pt : Canon.TopologicalSimplex 0}
    {W₁ : Set (Point (n + 1) a.len)} {B : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
    {φ' : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
    (hφ' : IsPatchOf σ.family.total W₁ B φ')
    {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
    (hFx : ∀ u, F (u, x) = F₀ (u, pt)) {y : Coord (n + 1)} (hyB : (y, x) ∈ B)
    (hdom : (y, pt) ∈ dom) (hax : y = Pi.single p (y p))
    (hev : ∀ᶠ e in 𝓝 y, inclLinear (n + 1) N (φ' (e, x)) = inclLinear (n + 1) N₀ (φ (e, pt)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Q (ofJet (chartAxisJet σ φ' F p (y, x) r)) := by
  have hd : ∀ w, inclLinear (n + 1) N (fibreDeriv φ' (y, x) w) =
      inclLinear (n + 1) N₀ (fibreDeriv φ (y, pt) w) :=
    inclLinear_congr_of_hasFDerivAt (hφ'.smooth.hasFDerivAt (q := (y, x)) hyB)
      (h.isPatch.smooth.hasFDerivAt (q := (y, pt)) hdom) hev
  have hmem := (h.isPatch.mem_inter hdom).2
  have hpt : inclPoint N (φ' (y, x), x) =
      (((inclPoint N₀ (φ (y, pt), pt)).1, x) : Point (n + 1) a.len) := by
    simp only [inclPoint_eq]
    rw [hev.self_of_nhds]
  have hv := hw.value_eq _ hmem
  obtain ⟨hM, hl⟩ := eq_coordinateFrame h.isPatch hdom (x := ⟨_, hmem⟩) rfl
    (M := coordinateFrame σ φ' (y, x)) fun i ↦ by
      rw [hv, ← hd]
      exact (hφ'.fibreDeriv_frame hyB i).trans
        (congrArg (fun z ↦ (value σ z).1 i) (Subtype.ext hpt))
  have hl' : coordinateTag σ φ' 0 (y, x) = coordinateTag ρ φ 0 (y, pt) := by
    rw [← hl, hv]
    exact (congrArg Prod.snd (hφ'.coordinateValue_eq hyB)).trans
      (congrArg (fun z ↦ (value σ z).2) (Subtype.ext hpt))
  have hA : (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp
      (fibreDeriv φ' (y, x)) = (ContinuousLinearMap.snd ℝ (Fin N₀ → ℝ) (Coord (n + 1))).comp
        (fibreDeriv φ (y, pt)) :=
    ContinuousLinearMap.ext fun w ↦ (congrArg Prod.snd (hd w) :)
  have := (forall_data_iff h.isPatch).1 h.data (y, pt) hdom hax r hr
  simpa only [chartAxisJet, hM, hl', hA, hFx] using this

/-- Coordinates moved along a curve in a coordinate are coordinates of a patch. -/
theorem exists_isPatchOf_moved {N : ℕ}
    {U T S B : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
    {ψ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
    {g ξ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1)}
    {cv : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)} (hU : IsOpen U)
    (hg : IsSmoothAlongFibres g U) (hT : IsOpen T) (hS : IsOpen S) (hSU : S ⊆ U)
    (hξ : IsSmoothAlongFibres ξ T) (hξbij : BijOn (fun q ↦ (ξ q, q.2)) T S)
    (hgξ : ∀ q ∈ T, g (ξ q, q.2) = q.1) (hcv : IsSmoothAlongFibres cv univ)
    (hcp : ∀ z, cv z p = 0) (hB : IsOpen B)
    (hBT : ∀ q ∈ B, (q.1 + cv (q.1 p, q.2), q.2) ∈ T)
    (hpatch : ∀ D ⊆ U, IsOpen D → ∃ W' : Set (Point (n + 1) a.len), IsOpen W' ∧
      IsPatchOf σ.family.total W' D ψ) :
    ∃ W₁ : Set (Point (n + 1) a.len), IsPatchOf σ.family.total W₁ B
      fun q ↦ ψ (ξ (q.1 + cv (q.1 p, q.2), q.2), q.2) := by
  set η : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    q.1 + cv (q.1 p, q.2)
  have hη : IsSmoothAlongFibres η B :=
    ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).add
      (hcv.comp (IsSmoothAlongFibres.of_contDiff (g := fun y : Coord (n + 1) ↦ y p)
        (contDiff_apply ℝ ℝ p)) isOpen_univ isOpen_univ (mapsTo_univ _ _))).mono (subset_univ _)
  set ζ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦ ξ (η q, q.2)
  have hζ : IsSmoothAlongFibres ζ B := hξ.comp hη hB hT fun q hq ↦ hBT q hq
  -- its inverse
  set θ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    g q - cv (g q p, q.2)
  have hθ : IsSmoothAlongFibres θ U :=
    IsSmoothAlongFibres.comp_contDiff (g := fun z : Coord (n + 1) × Coord (n + 1) ↦ z.1 - z.2)
      (contDiff_fst.sub contDiff_snd)
      (hg.prodMk (hcv.comp (IsSmoothAlongFibres.comp_contDiff (g := fun y : Coord (n + 1) ↦ y p)
        (contDiff_apply ℝ ℝ p) hg hU) hU isOpen_univ (mapsTo_univ _ _))) hU
  have hθζ : ∀ q ∈ B, θ (ζ q, q.2) = q.1 := fun q hq ↦ by
    change g (ξ (η q, q.2), q.2) - cv (g (ξ (η q, q.2), q.2) p, q.2) = q.1
    rw [hgξ _ (hBT q hq)]
    simp [hcp]
  set Φ : Coord (n + 1) × Canon.TopologicalSimplex a.len →
      Coord (n + 1) × Canon.TopologicalSimplex a.len := fun q ↦ (θ q, q.2)
  set B' := S ∩ Φ ⁻¹' B
  have hB' : IsOpen B' :=
    ((hθ.continuousOn.mono hSU).prodMk continuousOn_snd).isOpen_inter_preimage hS hB
  obtain ⟨W₁, -, hWp⟩ := hpatch B' (fun q hq ↦ hSU hq.1) hB'
  have hbij : BijOn (fun q ↦ (ζ q, q.2)) B B' := by
    refine ⟨fun q hq ↦ ⟨hξbij.mapsTo (hBT q hq), ?_⟩, fun q hq q' hq' e ↦ ?_,
      fun q hq ↦ ⟨Φ q, hq.2, ?_⟩⟩
    · change (θ (ζ q, q.2), q.2) ∈ B
      rwa [hθζ q hq]
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have e' := congrArg θ e
      simp only [hθζ q hq, hθζ q' hq'] at e'
      exact Prod.ext e' e₂
    · obtain ⟨t, ht, rfl⟩ := hξbij.surjOn hq.1
      have eg : g (ξ t, t.2) = t.1 := hgξ t ht
      change (ξ (θ (ξ t, t.2) + cv (θ (ξ t, t.2) p, t.2), t.2), t.2) = (ξ t, t.2)
      simp [θ, eg, hcp]
  have himm : ∀ q ∈ B, Injective (fibreDeriv ζ q) := fun q hq u v huv ↦ by
    have hd₁ := HasFDerivAt.comp (g := fun e ↦ θ (e, q.2)) q.1
      (hθ.hasFDerivAt (q := (ζ q, q.2)) (hSU (hbij.mapsTo hq).1)) (hζ.hasFDerivAt hq)
    have hev : (fun e ↦ θ (ζ (e, q.2), q.2)) =ᶠ[𝓝 q.1] id :=
      eventually_of_mem ((hB.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun e he ↦ hθζ (e, q.2) he
    have hd := hd₁.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq hev)
    exact (DFunLike.congr_fun hd u).symm.trans
      ((congrArg (fibreDeriv θ (ζ q, q.2)) huv).trans (DFunLike.congr_fun hd v))
  exact ⟨W₁, hWp.comp hB hζ hbij himm⟩

/-- **A chart carried to nearby parameters.** Around a compact set of points of a window in a
chart of the form, the family has a chart of the form with no condition on the data, which at
the parameter has the points, the function and the domain of the given one. -/
theorem IsBirthChart.exists_chart_near {N₀ : ℕ} (hw : Tower.IsWindowAt σ x c j ρ)
    {W : Set (Point (n + 1) 0)} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N₀ → ℝ) × Coord (n + 1)}
    {F₀ : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ}
    {sh₀ : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)}
    (h : IsBirthChart p Q ρ W dom φ F₀ sh₀) (pt : Canon.TopologicalSimplex 0)
    {K : Set (Point (n + 1) a.len)} (hK : IsCompact K)
    (hKW : ∀ z ∈ K, z.2 = x ∧ ((z.1, pt) : Point (n + 1) 0) ∈ W ∩ ρ.family.total) :
    ∃ (N : ℕ) (W₁ : Set (Point (n + 1) a.len))
      (B : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len))
      (φ' : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1))
      (F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ)
      (sh : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)) (C : Set (Coord (n + 1))),
      IsBirthChart p (fun _ ↦ True) σ W₁ B φ' F sh ∧ (∀ u, F (u, x) = F₀ (u, pt)) ∧
      IsCompact C ∧ (∀ e ∈ C, (e, x) ∈ B) ∧ (∀ z ∈ K, ∃ e ∈ C, inclPoint N (φ' (e, x), x) = z) ∧
      ∀ e, (e, x) ∈ B → (e, pt) ∈ dom ∧
        inclLinear (n + 1) N (φ' (e, x)) = inclLinear (n + 1) N₀ (φ (e, pt)) := by
  classical
  obtain ⟨N, U, ψ, C, hU, hC, hCU, hψ, -, -, htimes, hKC, hpatch⟩ :=
    h.isPatch.exists_near hw pt hK hKW
  have hψx : ∀ e, (e, x) ∈ U → (e, pt) ∈ dom ∧ (ψ (e, x)).2 = (φ (e, pt)).2 := fun e he ↦
    ⟨(htimes e he).1, (congrArg Prod.snd (htimes e he).2 :)⟩
  -- the rows and the other coordinates
  obtain ⟨g, hg, hgx, hgrow⟩ := h.exists_rowsBack hU hψ hψx
  obtain ⟨ξ, T, S, hT, hS, hSU, hCT, hξ, hξbij, hgξ, hξx⟩ :=
    exists_coordinates_near hU hg hgx hC hCU
  -- the last time in these coordinates, and the moved axis
  have hψξ : IsSmoothAlongFibres (fun q ↦ ψ (ξ q, q.2)) T :=
    hψ.comp hξ hT hU fun q hq ↦ hSU (hξbij.mapsTo hq)
  have hTU : ∀ e, (e, x) ∈ T → (e, x) ∈ U := fun e he ↦ by
    have := hSU (hξbij.mapsTo he)
    simpa [hξx e he] using this
  have hF₀ : ContDiff ℝ ∞ fun e ↦ F₀ (e, pt) :=
    contDiff_iff_contDiffAt.2 fun e ↦ h.smooth.1 (e, pt) trivial
  obtain ⟨F, cv, B, hF, hcv, hcp, hcx, hFx, hfold, hB, hCB, hBG⟩ :=
    exists_axisFunction_extension hF₀ (h.isAxisFunction pt) hT
      (G := fun q ↦ (ψ (ξ q, q.2)).2 (Fin.last n))
      (hψξ.comp_left ((ContinuousLinearMap.proj (Fin.last n)).comp (ContinuousLinearMap.snd ℝ _ _)))
      (x := x) (fun u hu ↦ by
        change (ψ (ξ (u, x), x)).2 (Fin.last n) = _
        rw [hξx u hu, (hψx u (hTU u hu)).2]
        exact h.last _ (hψx u (hTU u hu)).1) hC hCT
  obtain ⟨W₁, hφ'⟩ := exists_isPatchOf_moved hU hg hT hS hSU hξ hξbij hgξ hcv hcp hB
    (fun q hq ↦ (hBG q hq).1) hpatch
  set η : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    q.1 + cv (q.1 p, q.2)
  set ζ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦ ξ (η q, q.2)
  set φ' : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1) :=
    fun q ↦ ψ (ζ q, q.2)
  have hζx : ∀ e, (e, x) ∈ B → ζ (e, x) = e ∧ (e, x) ∈ U := fun e he ↦ by
    have hT' : (e, x) ∈ T := by simpa [hcx] using (hBG _ he).1
    exact ⟨by simp [ζ, η, hcx, hξx e hT'], hTU e hT'⟩
  refine ⟨N, W₁, B, φ', F, fun w ↦ cv w + sh₀ (w.1, pt), C,
    ⟨hφ', hF, hcv.add (IsSmoothAlongFibres.of_contDiff (g := fun X ↦ sh₀ (X, pt))
      (contDiff_iff_contDiffAt.2 fun X ↦ h.smooth_shift.1 (X, pt) trivial)), hfold,
      fun w ↦ by simp [hcp, h.shift_axis], fun q hq ↦ (hBG q hq).2.symm, fun q hq i hi ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩, hFx, hC, hCB, fun z hz ↦ ?_, fun e he ↦ ?_⟩
  · have hg' : g (ζ q, q.2) = η q := hgξ _ (hBG q hq).1
    have hi' := hgrow (ζ q, q.2) i hi
    rw [hg'] at hi'
    simp only [η, Pi.add_apply, hcp, add_zero] at hi' ⊢
    linarith
  · obtain ⟨e, he, rfl⟩ := hKC z hz
    exact ⟨e, he, by simp [φ', (hζx e (hCB e he)).1]⟩
  · obtain ⟨hd, he'⟩ := htimes e (hζx e he).2
    exact ⟨hd, by simpa [φ', (hζx e he).1] using he'⟩

/-- **The window property.** A compact set of points of a window in a part with the form of a
birth has an open neighbourhood with that form in the family, for an open condition. -/
theorem IsBirthChart.window {N₀ : ℕ} (hw : Tower.IsWindowAt σ x c j ρ) {W : Set (Point (n + 1) 0)}
    {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N₀ → ℝ) × Coord (n + 1)}
    {F₀ : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ}
    {sh₀ : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)}
    (h : IsBirthChart p Q ρ W dom φ F₀ sh₀) (hQ : IsOpenCondition Q)
    {K : Set (Point (n + 1) a.len)} (hK : IsCompact K)
    (hKW : ∀ z ∈ K, z.2 = x ∧ ((z.1, (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0)) :
      Point (n + 1) 0) ∈ W ∩ ρ.family.total) :
    ∃ W', IsOpen W' ∧ K ⊆ W' ∧ birthFormPart p Q σ W' := by
  classical
  set pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  obtain ⟨N, W₁, B, φ', F, sh, C, h', hFx, hC, hCB, hKC, htimes⟩ :=
    h.exists_chart_near hw pt hK hKW
  have hφ' := h'.isPatch
  have hB := hφ'.isOpen
  -- the data on the axis stay at the parameters nearby
  obtain ⟨C₂, hC₂, hCC₂, hC₂B⟩ :=
    exists_compact_between hC (hB.preimage (Continuous.prodMk_left x)) hCB
  set K₂ := C₂ ∩ {y | y = Pi.single p (y p)}
  have hK₂ : IsCompact K₂ := hC₂.inter_right (isClosed_eq continuous_id
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp (continuous_apply p)))
  have hdata₀ : ∀ y ∈ K₂, ∀ r ∈ Icc (0 : ℝ) 1,
      Q (ofJet (chartAxisJet σ φ' F p (y, x) r)) := by
    rintro y ⟨hy, hax⟩ r hr
    exact h.condition_chartAxisJet hw hφ' hFx (hC₂B hy) (htimes y (hC₂B hy)).1 hax
      (eventually_of_mem ((hB.preimage (Continuous.prodMk_left x)).mem_nhds (hC₂B hy))
        fun e he ↦ (htimes e he).2) hr
  obtain ⟨O, hO, hxO, hOdata⟩ := eventually_nhds_iff.1
    (eventually_axis_data hφ' h'.smooth hQ hK₂ (fun y hy ↦ hC₂B hy.1) hdata₀) |>.imp
      fun O hO ↦ (⟨hO.2.1, hO.2.2, hO.1⟩ : IsOpen O ∧ x ∈ O ∧ _)
  set D := B ∩ interior C₂ ×ˢ O
  obtain ⟨W', hW', hWD⟩ := hφ'.exists_isPatchOf_subset (D := D) inter_subset_left
    (hB.inter (isOpen_interior.prod hO))
  refine ⟨W', hW', fun z hz ↦ ?_, N, D, φ', F, sh, hWD, h'.smooth, h'.smooth_shift,
    h'.isAxisFunction, h'.shift_axis, fun q hq ↦ h'.last q hq.1, fun q hq ↦ h'.row q hq.1, ?_⟩
  · obtain ⟨e, he, rfl⟩ := hKC z hz
    exact (hWD.image_eq.subset (mem_image_of_mem _
      (show (e, x) ∈ D from ⟨hCB e he, hCC₂ he, hxO⟩))).1
  · refine (forall_data_iff hWD).2 fun q hq hax r hr ↦ ?_
    exact hOdata q.2 hq.2.2 q.1 ⟨interior_subset hq.2.1, hax⟩ r hr

/-- The form of a birth with an open condition is a property of parts. -/
theorem isPartProperty_birthFormPart (hQ : IsOpenCondition Q) :
    Tower.IsPartProperty (birthFormPart p Q) where
  piece hτ _ h := birthFormPart_piece hτ h
  window hw _ _ h _ hK hKW := by
    obtain ⟨N₀, dom, φ, F, sh, h⟩ := h
    exact h.window hw hQ hK hKW

end CobordismGeneral.Generation

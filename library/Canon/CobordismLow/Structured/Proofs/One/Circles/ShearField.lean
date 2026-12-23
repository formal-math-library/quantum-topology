import Canon.CobordismLow.DimensionOne.Proofs.Circles.Spread
import Canon.CobordismLow.DimensionOne.Proofs.Circles.TimeShear
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily

/-!
# Sheared families with fields

A shear of the time in the gaps of a family fits it, so it moves the family with a field of any
kind.  A small profile shears every pullback of such a family by every amount, compatibly with
further pullbacks, and the sheared pullback has no level piece where the sheared time spreads all
compact pieces.

## Main definitions

* `CobordismLow.DimensionOne.TimeShear.pull`: the shear of a pullback.
* `CobordismLow.DimensionOne.shearPullField`: the sheared pullback.

## Main results

* `CobordismLow.DimensionOne.TimeShear.fits`: shears fit.
* `CobordismLow.DimensionOne.pullField_shearPullField`, `shearPullField_zero`.
* `CobordismLow.DimensionOne.hasNoLevelPiece_shearPull`.
-/

open CategoryTheory Opposite Set Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)

noncomputable section

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a b c : SimplexCategory} {N : ℕ} {D : FieldType 1}

/-- Spreading the compact pieces passes to pullbacks. -/
theorem Spreads.pull {σ : BordismFamily 1 m k b.len} {T : Point 1 b.len → ℝ} {μ : ℝ}
    (h : Spreads σ univ T μ)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    Spreads (pullFamily u σ) univ (fun p => T (p.1, u p.2)) μ := fun s U hU => by
  simp only [memberAt_pullFamily]
  exact fun hc e he _ => h (u s) U hU hc e he trivial

/-- A shear in the gaps of a family fits it. -/
theorem TimeShear.fits {σ : BordismFamily 1 m k a.len} (F : TimeShear (σ.intervals 0) N)
    (h : IsChartBound σ N) : F.toMove.Fits σ where
  chart := h
  exists_support := by
    obtain ⟨B, hB, hBbox, hband⟩ := exists_isCompact_band (σ.intervals 0)
    let B' : Set ((Fin 1 → ℝ) × Canon.TopologicalSimplex a.len) :=
      (fun q : ℝ × Canon.TopologicalSimplex a.len => ((fun _ => q.1 : Fin 1 → ℝ), q.2)) '' B
    refine ⟨B', hB.image ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd), ?_,
      fun p _ => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hBbox q hq
    · have hmem : ∀ {w : Fin 1 → ℝ},
          w 0 ∈ Ioo ((σ.intervals 0).hi 0 p.2) ((σ.intervals 0).lo (Fin.last _) p.2) →
            (w, p.2) ∈ B' := fun hw =>
        ⟨_, hband _ _ hw, Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl⟩
      by_cases h0 : p.1.2 0 ∈ Ioo ((σ.intervals 0).hi 0 p.2) ((σ.intervals 0).lo (Fin.last _) p.2)
      · refine Or.inr ⟨hmem h0, hmem ?_⟩
        show (F.toMove.apply p).1.2 0 ∈ _
        by_contra hn
        rw [← (F.time_apply_eq_iff (gapBump_eq_zero (σ.intervals 0) (Or.inl hn))).1 rfl] at hn
        exact hn h0
      · refine Or.inl (funext fun i => ?_)
        rw [Subsingleton.elim i 0]
        show F.change (p.1.2 0) p.2 _ = 0
        simp [TimeShear.change, gapBump_eq_zero (σ.intervals 0) (Or.inl h0)]
  submersive β p hp i j hj w := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have he := (F.time_apply_eq_iff (gapBump_eq_zero (σ.intervals 0) (Or.inr ⟨j, hj⟩))).1 rfl
    rw [← he] at hj
    obtain ⟨v, hv, hvw⟩ := (σ.isBordismFamily β).submersive p hp 0 j hj w
    refine ⟨F.toMove.tangentMap p v, Submodule.mem_map_of_mem hv, fun i _ => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [F.time_tangentMap (gapBump_eq_zero (σ.intervals 0) (Or.inr ⟨j, hj⟩))]
    exact hvw 0 le_rfl

/-- The shear of a pullback by another amount, with the same profile. -/
def TimeShear.pull {σ : BordismFamily 1 m k b.len} (F : TimeShear (σ.intervals 0) N)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    TimeShear ((pullFamily u σ).intervals 0) N where
  amount := r
  profile := F.profile
  contDiff := F.contDiff
  small t s x := F.small t (u s) x

variable {σ : StructuredFamily (fieldStructure D) m k b}
  (F : TimeShear (σ.1.intervals 0) N) (h : IsChartBound σ.1 N)

/-- The sheared pullback of a family with a field. -/
def shearPullField (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure D) m k a :=
  Move.moveField (pullField u σ) ((F.pull u r).fits (h.pull u))

/-- A pullback of a sheared pullback is the sheared pullback. -/
theorem pullField_shearPullField
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval))
    (v : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)) :
    pullField v (shearPullField F h u r) = shearPullField F h (u.comp v) (r.comp v) :=
  Generic.pullField_moveField (pullField u σ) ((F.pull u r).fits (h.pull u)) v

/-- With amount zero the shear does nothing. -/
theorem shearPullField_zero (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    {r : C(Canon.TopologicalSimplex a.len, unitInterval)} (hr : ∀ s, (r s : ℝ) = 0) :
    shearPullField F h u r = pullField u σ :=
  Generic.moveField_eq_self _ _ fun q => Prod.ext rfl (funext fun _ => by
    show (r q.2 : ℝ) * _ = 0
    rw [hr, zero_mul])

/-- A sheared pullback has no level piece where the sheared time spreads all compact pieces. -/
theorem hasNoLevelPiece_shearPull
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval))
    (hsp : ∀ s, ∃ μ, 0 < μ ∧
      Spreads (pullFamily u σ.1) univ (shearedTime (pullFamily u σ.1) F.profile (r s)) μ) :
    HasNoLevelPiece (shearPullField F h u r).1 := by
  intro s U hU hc t ht
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
  set G := (F.pull u r).toMove
  let φ : Canon.Bordism.Ambient 1 → Canon.Bordism.Ambient 1 := fun x => (G.homeo (x, s)).1
  let ψ : Canon.Bordism.Ambient 1 → Canon.Bordism.Ambient 1 := fun x => (G.homeo.symm (x, s)).1
  have hφ : Continuous φ :=
    continuous_fst.comp (G.homeo.continuous.comp (Continuous.prodMk_left s))
  have hψ : Continuous ψ :=
    continuous_fst.comp (G.homeo.symm.continuous.comp (Continuous.prodMk_left s))
  have hψφ : ∀ x, ψ (φ x) = x := fun x =>
    congrArg Prod.fst (G.homeo.symm_apply_apply (x, s))
  have hφψ : ∀ x, φ (ψ x) = x := fun x =>
    congrArg Prod.fst (G.homeo.apply_symm_apply (x, s))
  have hmem : ∀ x, x ∈ memberAt (shearPullField F h u r).1 s ↔
      ψ x ∈ memberAt (pullFamily u σ.1) s :=
    fun x => ((F.pull u r).fits (h.pull u)).mem_total_moveFamily (x, s)
  have heq : φ ⁻¹' U ∩ memberAt (pullFamily u σ.1) s =
      ψ '' (U ∩ memberAt (shearPullField F h u r).1 s) := by
    refine Subset.antisymm (fun x hx => ⟨φ x, ⟨hx.1, ?_⟩, hψφ x⟩) ?_
    · rw [hmem, hψφ]
      exact hx.2
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨show φ (ψ x) ∈ U by rw [hφψ]; exact hx.1, (hmem x).1 hx.2⟩
  obtain ⟨μ, hμ, hS⟩ := hsp s
  obtain ⟨x, hx, x', hx', hle⟩ := hS s (φ ⁻¹' U) (hU.preimage hφ)
    (by rw [heq]; exact hc.image hψ) (ψ y) (by rw [heq]; exact ⟨y, hy, rfl⟩) trivial
  have hT : ∀ z ∈ φ ⁻¹' U ∩ memberAt (pullFamily u σ.1) s,
      shearedTime (pullFamily u σ.1) F.profile (r s) (z, s) = t := fun z hz => by
    have := ht (φ z) ⟨hz.1, by rw [hmem, hψφ]; exact hz.2⟩
    exact this
  rw [hT x hx, hT x' hx', sub_self, abs_zero] at hle
  exact hμ.not_ge hle

end CobordismLow.DimensionOne
